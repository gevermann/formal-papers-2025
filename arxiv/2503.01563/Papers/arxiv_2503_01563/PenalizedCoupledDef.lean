module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorothee Henke, Henri Lefebvre, Martin
   Schmidt, and Johannes Thürauf, "On Coupling Constraints in Pessimistic Linear Bilevel
   Optimization", arXiv:2503.01563v3 (2026-05-07 revision), https://arxiv.org/abs/2503.01563.
   Original paper copyright (c) 2025-2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2503_01563.Defs

/-!
# Exact-Penalty Uncoupled Optimistic Reformulation

This module defines the exact-penalty uncoupled optimistic reformulation
`penalizedCoupledOptimistic P κ` for an optimistic linear bilevel problem with coupling
constraints (`CoupledOptimisticBilevel`), and establishes its lower-level optimality
characterization, polynomial bit-encoding size bound, and upper-level lower boundedness
for Section 3.2 of `arXiv:2503.01563v3`.

## Main declarations

- `Papers.arxiv_2503_01563.penalizedCoupledOptimistic`,
  `Papers.arxiv_2503_01563.penalizedCoupledOptimistic_toReal`,
  `Papers.arxiv_2503_01563.couplingViolation`.
- `Papers.arxiv_2503_01563.mem_penalizedCoupledOptimistic_lowerArgmin_iff`,
  `Papers.arxiv_2503_01563.penalizedCoupledOptimistic_isFeasible_of_isCompact`,
  `Papers.arxiv_2503_01563.penalizedCoupledOptimistic_objective_le_of_isFeasible`.
- `Papers.arxiv_2503_01563.penalizedCoupledOptimistic_bitSize_le`,
  `Papers.arxiv_2503_01563.penalizedCoupledOptimistic_bddBelow`.

## Source correspondence

Anchored to `opt-w-cc-to-opt-wo-cc.tex` (`arXiv:2503.01563v3`,
2026-05-07):
- Theorem 3.4 (`opt-w-cc-to-opt-wo-cc.tex:12-38`): `penalizedCoupledOptimistic`,
  `couplingViolation`, `mem_penalizedCoupledOptimistic_lowerArgmin_iff`,
  `penalizedCoupledOptimistic_isFeasible_of_isCompact`, `penalizedCoupledOptimistic_bitSize_le`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2503_01563

open scoped Matrix

/-! ### 1. Exact-penalty uncoupled optimistic reformulation and lower-level structure -/

section PenalizedDef

/-- Exact-penalty reformulation of a `CoupledOptimisticBilevel` problem `P` into an
`UncoupledOptimisticBilevel` problem with slack variable `ε ≥ 0` in the lower level and penalty
`κ * ε` in the upper-level follower objective. -/
@[expose] def penalizedCoupledOptimistic {ι_x ι_y μ_u μ_c μ_l R : Type*} [Ring R]
    (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l R) (κ : R) :
    UncoupledOptimisticBilevel ι_x (ι_y ⊕ Unit) μ_u ((μ_c ⊕ μ_l) ⊕ Unit) R where
  G := P.G
  g := P.g
  c := P.c
  d := Sum.elim P.d (fun _ ↦ κ)
  f := Sum.elim P.f (fun _ ↦ 0)
  C := Matrix.of (Sum.elim (Sum.elim (fun i j ↦ P.A i j) (fun l j ↦ P.C l j)) (fun _ ↦ 0))
  D := Matrix.of (Sum.elim
    (Sum.elim (fun i ↦ Sum.elim (P.B i) (fun _ ↦ 1)) (fun l ↦ Sum.elim (P.D l) (fun _ ↦ 0)))
    (fun _ ↦ Sum.elim 0 (fun _ ↦ 1)))
  b := Sum.elim (Sum.elim P.a P.b) (fun _ ↦ 0)

lemma penalizedCoupledOptimistic_def {ι_x ι_y μ_u μ_c μ_l R : Type*} [Ring R]
    (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l R) (κ : R) :
    penalizedCoupledOptimistic P κ =
      { G := P.G, g := P.g, c := P.c
        d := Sum.elim P.d (fun _ ↦ κ)
        f := Sum.elim P.f (fun _ ↦ 0)
        C := Matrix.of (Sum.elim (Sum.elim (fun i j ↦ P.A i j) (fun l j ↦ P.C l j)) (fun _ ↦ 0))
        D := Matrix.of (Sum.elim
          (Sum.elim (fun i ↦ Sum.elim (P.B i) (fun _ ↦ 1)) (fun l ↦ Sum.elim (P.D l) (fun _ ↦ 0)))
          (fun _ ↦ Sum.elim 0 (fun _ ↦ 1)))
        b := Sum.elim (Sum.elim P.a P.b) (fun _ ↦ 0) } := rfl

@[simp] lemma penalizedCoupledOptimistic_G {ι_x ι_y μ_u μ_c μ_l R : Type*} [Ring R]
    (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l R) (κ : R) :
    (penalizedCoupledOptimistic P κ).G = P.G := rfl
@[simp] lemma penalizedCoupledOptimistic_g {ι_x ι_y μ_u μ_c μ_l R : Type*} [Ring R]
    (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l R) (κ : R) :
    (penalizedCoupledOptimistic P κ).g = P.g := rfl
@[simp] lemma penalizedCoupledOptimistic_c {ι_x ι_y μ_u μ_c μ_l R : Type*} [Ring R]
    (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l R) (κ : R) :
    (penalizedCoupledOptimistic P κ).c = P.c := rfl
@[simp] lemma penalizedCoupledOptimistic_d {ι_x ι_y μ_u μ_c μ_l R : Type*} [Ring R]
    (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l R) (κ : R) :
    (penalizedCoupledOptimistic P κ).d = Sum.elim P.d (fun _ ↦ κ) := rfl
@[simp] lemma penalizedCoupledOptimistic_f {ι_x ι_y μ_u μ_c μ_l R : Type*} [Ring R]
    (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l R) (κ : R) :
    (penalizedCoupledOptimistic P κ).f = Sum.elim P.f (fun _ ↦ 0) := rfl
@[simp] lemma penalizedCoupledOptimistic_b {ι_x ι_y μ_u μ_c μ_l R : Type*} [Ring R]
    (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l R) (κ : R) :
    (penalizedCoupledOptimistic P κ).b = Sum.elim (Sum.elim P.a P.b) (fun _ ↦ 0) := rfl

/-- Casting `penalizedCoupledOptimistic P κ` from `ℚ` to `ℝ` commutes with `toReal`. -/
@[simp] theorem penalizedCoupledOptimistic_toReal {ι_x ι_y μ_u μ_c μ_l : Type*}
    (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ) (κ : ℚ) :
    (penalizedCoupledOptimistic P κ).toReal = penalizedCoupledOptimistic P.toReal (κ : ℝ) := by
  ext r w
  · simp [penalizedCoupledOptimistic_def]
  · simp [penalizedCoupledOptimistic_def]
  · simp [penalizedCoupledOptimistic_def]
  · rcases r with j | u <;> simp [penalizedCoupledOptimistic_def]
  · rcases r with j | u <;> simp [penalizedCoupledOptimistic_def]
  · rcases r with (i | l) | u <;> simp [penalizedCoupledOptimistic_def]
  · rcases r with (i | l) | u <;> rcases w with j | v <;> simp [penalizedCoupledOptimistic_def]
  · rcases r with (i | l) | u <;> simp [penalizedCoupledOptimistic_def]

end PenalizedDef

section PenalizedUpper
variable {ι_x ι_y μ_u μ_c μ_l : Type*} [Fintype ι_x]

@[simp] lemma penalizedCoupledOptimistic_upperSet
    (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ) (κ : ℝ) :
    (penalizedCoupledOptimistic P κ).upperSet = P.upperSet := rfl

end PenalizedUpper

section PenalizedLowerLevel
variable {ι_x ι_y μ_u μ_c μ_l : Type*} [Fintype ι_x] [Fintype ι_y]

/-- Nonnegative infinity-norm coupling-constraint violation at `(x, y)`:
$\max(0, \max_{i} (a_i - (Ax)_i - (By)_i))$. -/
@[expose] def couplingViolation [Fintype μ_c] (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ)
    (x : ι_x → ℝ) (y : ι_y → ℝ) : ℝ :=
  Finset.univ.fold max 0 fun i : μ_c ↦ P.a i - (P.A *ᵥ x) i - (P.B *ᵥ y) i

lemma couplingViolation_def [Fintype μ_c] (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ)
    (x : ι_x → ℝ) (y : ι_y → ℝ) :
    couplingViolation P x y =
      Finset.univ.fold max 0 fun i : μ_c ↦ P.a i - (P.A *ᵥ x) i - (P.B *ᵥ y) i := rfl

lemma couplingViolation_nonneg [Fintype μ_c] (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ)
    (x : ι_x → ℝ) (y : ι_y → ℝ) : 0 ≤ couplingViolation P x y := by
  classical
  unfold couplingViolation
  induction (Finset.univ : Finset μ_c) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact le_max_of_le_right ih

lemma le_couplingViolation [Fintype μ_c] (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ)
    (x : ι_x → ℝ) (y : ι_y → ℝ) (i : μ_c) :
    P.a i - (P.A *ᵥ x) i - (P.B *ᵥ y) i ≤ couplingViolation P x y := by
  classical
  unfold couplingViolation
  have hi : i ∈ (Finset.univ : Finset μ_c) := Finset.mem_univ i
  revert hi
  induction (Finset.univ : Finset μ_c) using Finset.induction_on with
  | empty => intro hi; simp at hi
  | insert a s ha ih =>
    intro hi
    rw [Finset.fold_insert ha]
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih his)

lemma couplingViolation_le_iff [Fintype μ_c] {P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ}
    {x : ι_x → ℝ} {y : ι_y → ℝ} {ε : ℝ} :
    couplingViolation P x y ≤ ε ↔
      0 ≤ ε ∧ ∀ i : μ_c, P.a i ≤ (P.A *ᵥ x) i + (P.B *ᵥ y) i + ε := by
  rw [couplingViolation_def, Finset.fold_max_le]
  refine and_congr_right fun _ ↦ ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
  · have hi := h i (Finset.mem_univ i); linarith
  · have hi := h i; linarith

lemma couplingViolation_eq_zero_iff [Fintype μ_c]
    {P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ} {x : ι_x → ℝ} {y : ι_y → ℝ} :
    couplingViolation P x y = 0 ↔ P.a ≤ P.A *ᵥ x + P.B *ᵥ y := by
  rw [le_antisymm_iff, couplingViolation_le_iff]
  refine ⟨fun ⟨⟨_, h⟩, _⟩ i ↦ by simpa using h i, fun h ↦ ⟨⟨le_rfl, fun i ↦ ?_⟩,
    couplingViolation_nonneg P x y⟩⟩
  have hi := h i; simp only [Pi.add_apply] at hi; linarith

lemma continuous_couplingViolation [Fintype μ_c]
    (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ) (x : ι_x → ℝ) :
    Continuous (couplingViolation P x) := by
  classical
  have hcont_i : ∀ i : μ_c, Continuous fun y : ι_y → ℝ ↦ P.a i - (P.A *ᵥ x) i - (P.B *ᵥ y) i := by
    intro i
    let ℓ : (ι_y → ℝ) →L[ℝ] ℝ := ∑ j : ι_y, P.B i j • ContinuousLinearMap.proj j
    have hℓ : (fun y : ι_y → ℝ ↦ (P.B *ᵥ y) i) = ℓ := by ext y; simp [ℓ, Matrix.mulVec, dotProduct]
    have hB : Continuous fun y : ι_y → ℝ ↦ (P.B *ᵥ y) i := hℓ ▸ ℓ.continuous
    exact continuous_const.sub hB
  unfold couplingViolation
  induction (Finset.univ : Finset μ_c) using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.fold_insert ha]
    exact (hcont_i a).max ih

@[grind =] lemma mem_penalizedCoupledOptimistic_lowerFeasible_iff
    {P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ} {κ : ℝ} {x : ι_x → ℝ}
    {w : ι_y ⊕ Unit → ℝ} :
    w ∈ (penalizedCoupledOptimistic P κ).lowerFeasible x ↔
      (fun j ↦ w (.inl j)) ∈ P.lowerFeasible x ∧ 0 ≤ w (.inr ()) ∧
        ∀ i : μ_c, P.a i ≤ (P.A *ᵥ x) i + (P.B *ᵥ (fun j ↦ w (.inl j))) i + w (.inr ()) := by
  rw [(penalizedCoupledOptimistic P κ).mem_lowerFeasible_iff, P.mem_lowerFeasible_iff]
  simp only [Pi.le_def, Pi.add_apply, Sum.forall, penalizedCoupledOptimistic_def, Matrix.mulVec,
    dotProduct, Fintype.sum_sum_type, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
    zero_mul, one_mul, Finset.sum_const_zero, add_zero, zero_add, Finset.univ_unique,
    Finset.sum_singleton, Unique.forall_iff, add_assoc]
  tauto

/-- Lower-level optimal solution set `S'(x)` of `penalizedCoupledOptimistic P κ`. -/
@[grind =] theorem mem_penalizedCoupledOptimistic_lowerArgmin_iff [Fintype μ_c]
    {P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ} {κ : ℝ} {x : ι_x → ℝ}
    {w : ι_y ⊕ Unit → ℝ} :
    w ∈ (penalizedCoupledOptimistic P κ).lowerArgmin x ↔
      (fun j ↦ w (.inl j)) ∈ P.lowerArgmin x ∧
        couplingViolation P x (fun j ↦ w (.inl j)) ≤ w (.inr ()) := by
  rw [(penalizedCoupledOptimistic P κ).mem_lowerArgmin_iff,
    mem_penalizedCoupledOptimistic_lowerFeasible_iff, P.mem_lowerArgmin_iff,
    couplingViolation_le_iff]
  have hf_dot (z : ι_y ⊕ Unit → ℝ) :
      (penalizedCoupledOptimistic P κ).f ⬝ᵥ z = P.f ⬝ᵥ (fun j ↦ z (.inl j)) := by
    simp [penalizedCoupledOptimistic_f, dotProduct, Fintype.sum_sum_type]
  simp only [hf_dot]
  refine ⟨fun ⟨⟨hyFeas, hε0, hc⟩, hmin⟩ ↦ ⟨⟨hyFeas, fun y' hy' ↦ ?_⟩, hε0, hc⟩,
    fun ⟨⟨hyFeas, hmin⟩, hε0, hc⟩ ↦ ⟨⟨hyFeas, hε0, hc⟩, fun w' hw' ↦ ?_⟩⟩
  · have hw'_feas : Sum.elim y' (fun _ ↦ couplingViolation P x y') ∈
        (penalizedCoupledOptimistic P κ).lowerFeasible x :=
      mem_penalizedCoupledOptimistic_lowerFeasible_iff.mpr
        ⟨hy', couplingViolation_le_iff.mp le_rfl⟩
    exact hmin _ hw'_feas
  · rw [mem_penalizedCoupledOptimistic_lowerFeasible_iff] at hw'
    exact hmin _ hw'.1

/-- Under nonempty compact `P.lowerFeasible x`, for any `κ ≥ 0` and `x ∈ P.upperSet`,
`penalizedCoupledOptimistic P κ` is bilevel feasible at `x` and attains its objective at some
`y ∈ P.lowerArgmin x` with slack `ε = couplingViolation P x y`. -/
theorem penalizedCoupledOptimistic_isFeasible_of_isCompact [Fintype μ_c]
    {P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ} {κ : ℝ} (hκ : 0 ≤ κ) {x : ι_x → ℝ}
    (hx : x ∈ P.upperSet) (hne : (P.lowerFeasible x).Nonempty)
    (hK : IsCompact (P.lowerFeasible x)) :
    (penalizedCoupledOptimistic P κ).IsFeasible x ∧
      ∃ y ∈ P.lowerArgmin x,
        (penalizedCoupledOptimistic P κ).objective x =
          P.c ⬝ᵥ x + P.d ⬝ᵥ y + κ * couplingViolation P x y := by
  obtain ⟨hane, hKS⟩ := lowerArgmin_nonempty_and_isCompact (f := P.f) hne hK
  have hcont : Continuous fun y : ι_y → ℝ ↦ P.d ⬝ᵥ y + κ * couplingViolation P x y := by
    let ℓ : (ι_y → ℝ) →L[ℝ] ℝ := ∑ j : ι_y, P.d j • ContinuousLinearMap.proj j
    have hℓ : (fun y : ι_y → ℝ ↦ P.d ⬝ᵥ y) = ℓ := by ext y; simp [ℓ, dotProduct]
    exact (hℓ ▸ ℓ.continuous).add (continuous_const.mul (continuous_couplingViolation P x))
  obtain ⟨y₀, hy₀, hmin⟩ := hKS.exists_isMinOn hane hcont.continuousOn
  let w₀ : ι_y ⊕ Unit → ℝ := Sum.elim y₀ (fun _ ↦ couplingViolation P x y₀)
  have hw₀ : w₀ ∈ (penalizedCoupledOptimistic P κ).lowerArgmin x :=
    mem_penalizedCoupledOptimistic_lowerArgmin_iff.mpr ⟨hy₀, le_rfl⟩
  have hdot (w : ι_y ⊕ Unit → ℝ) :
      (penalizedCoupledOptimistic P κ).d ⬝ᵥ w =
        P.d ⬝ᵥ (fun j ↦ w (.inl j)) + κ * w (.inr ()) := by
    simp [penalizedCoupledOptimistic_d, dotProduct, Fintype.sum_sum_type]
  have hw₀_min : ∀ w' ∈ (penalizedCoupledOptimistic P κ).lowerArgmin x,
      (penalizedCoupledOptimistic P κ).d ⬝ᵥ w₀ ≤ (penalizedCoupledOptimistic P κ).d ⬝ᵥ w' := by
    intro w' hw'
    rw [mem_penalizedCoupledOptimistic_lowerArgmin_iff] at hw'
    rw [hdot, hdot]
    simp only [w₀, Sum.elim_inl, Sum.elim_inr]
    exact (hmin hw'.1).trans (add_le_add_right (mul_le_mul_of_nonneg_left hw'.2 hκ) _)
  refine ⟨⟨hx, ⟨w₀, hw₀⟩, ⟨(penalizedCoupledOptimistic P κ).d ⬝ᵥ w₀,
      Set.forall_mem_image.mpr hw₀_min⟩⟩, y₀, hy₀, ?_⟩
  rw [(penalizedCoupledOptimistic P κ).objective_eq_of_isMin hw₀ hw₀_min, hdot]
  simp [w₀, add_assoc]

/-- Under nonempty compact `P.lowerFeasible x` and `0 ≤ κ`, `penalizedCoupledOptimistic P κ`
admits a lower-level optimal reaction `w₀` minimizing `(penalizedCoupledOptimistic P κ).d ⬝ᵥ ·`
over `(penalizedCoupledOptimistic P κ).lowerArgmin x`. -/
theorem penalizedCoupledOptimistic_exists_isMin_of_isCompact [Finite μ_c]
    {P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ} {κ : ℝ} (hκ : 0 ≤ κ) {x : ι_x → ℝ}
    (hx : x ∈ P.upperSet) (hne : (P.lowerFeasible x).Nonempty)
    (hK : IsCompact (P.lowerFeasible x)) :
    ∃ w₀ ∈ (penalizedCoupledOptimistic P κ).lowerArgmin x,
      ∀ w' ∈ (penalizedCoupledOptimistic P κ).lowerArgmin x,
        (penalizedCoupledOptimistic P κ).d ⬝ᵥ w₀ ≤ (penalizedCoupledOptimistic P κ).d ⬝ᵥ w' := by
  cases nonempty_fintype μ_c
  obtain ⟨hpen, y₀, hy₀, hobj⟩ :=
    penalizedCoupledOptimistic_isFeasible_of_isCompact hκ hx hne hK
  let w₀ : ι_y ⊕ Unit → ℝ := Sum.elim y₀ (fun _ ↦ couplingViolation P x y₀)
  have hw₀ : w₀ ∈ (penalizedCoupledOptimistic P κ).lowerArgmin x :=
    mem_penalizedCoupledOptimistic_lowerArgmin_iff.mpr ⟨hy₀, le_rfl⟩
  have hdot_w₀ : (penalizedCoupledOptimistic P κ).d ⬝ᵥ w₀ =
      P.d ⬝ᵥ y₀ + κ * couplingViolation P x y₀ := by
    simp [w₀, penalizedCoupledOptimistic_d, dotProduct, Fintype.sum_sum_type]
  refine ⟨w₀, hw₀, fun w' hw' ↦ ?_⟩
  have hle := (penalizedCoupledOptimistic P κ).objective_le_of_mem_lowerArgmin hpen hw'
  have hc : (penalizedCoupledOptimistic P κ).c = P.c := rfl
  rw [hobj, hc] at hle
  linarith

/-- For every `x` feasible for `P` and `κ : ℝ`, the penalized objective at `x` is at most
`P.objective x`. -/
theorem penalizedCoupledOptimistic_objective_le_of_isFeasible [Finite μ_c]
    {P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ} {κ : ℝ} {x : ι_x → ℝ}
    (hx : P.IsFeasible x) (hxf : (penalizedCoupledOptimistic P κ).IsFeasible x) :
    (penalizedCoupledOptimistic P κ).objective x ≤ P.objective x := by
  cases nonempty_fintype μ_c
  rw [(penalizedCoupledOptimistic P κ).objective_def, P.objective_def]
  refine add_le_add_right (le_csInf ?_ ?_) _
  · obtain ⟨y, hy⟩ := hx.2.1; exact ⟨P.d ⬝ᵥ y, y, hy, rfl⟩
  · rintro _ ⟨y, hy, rfl⟩
    rw [P.mem_coupledLowerArgmin_iff] at hy
    let w : ι_y ⊕ Unit → ℝ := Sum.elim y 0
    have hw : w ∈ (penalizedCoupledOptimistic P κ).lowerArgmin x :=
      mem_penalizedCoupledOptimistic_lowerArgmin_iff.mpr
        ⟨hy.1, by simp [w, couplingViolation_eq_zero_iff.mpr hy.2]⟩
    have hdw : (penalizedCoupledOptimistic P κ).d ⬝ᵥ w = P.d ⬝ᵥ y := by
      simp [w, penalizedCoupledOptimistic_d, dotProduct, Fintype.sum_sum_type]
    dsimp only
    exact hdw ▸ csInf_le hxf.2.2 ⟨w, hw, rfl⟩

end PenalizedLowerLevel

/-! ### 2. Polynomial bit-size bound and lower boundedness -/

section BitSizeAndBdd

private lemma ratEntryBitSize_zero : ratEntryBitSize 0 = 3 := by rw [ratEntryBitSize_def]; rfl
private lemma ratEntryBitSize_one : ratEntryBitSize 1 = 3 := by rw [ratEntryBitSize_def]; rfl

/-- The bit-encoding length of `penalizedCoupledOptimistic P κ` is bounded polynomially in
`P.bitSize` and `ratEntryBitSize κ`. -/
theorem penalizedCoupledOptimistic_bitSize_le {ι_x ι_y μ_u μ_c μ_l : Type*}
    [Fintype ι_x] [Fintype ι_y] [Fintype μ_u] [Fintype μ_c] [Fintype μ_l]
    (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ) (κ : ℚ) :
    (penalizedCoupledOptimistic P κ).bitSize ≤
      4 * P.bitSize ^ 2 + ratEntryBitSize κ + 12 := by
  have h2 : 2 ≤ P.bitSize := P.two_le_bitSize
  have hPdef := P.bitSize_def
  have hC : ratMatBitSize (penalizedCoupledOptimistic P κ).C =
      ratMatBitSize P.A + ratMatBitSize P.C + 3 * Fintype.card ι_x := by
    simp only [ratMatBitSize_def, penalizedCoupledOptimistic_def, Fintype.sum_sum_type,
      Fintype.card_unique, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
      ratEntryBitSize_zero, Finset.sum_const, Finset.card_univ, smul_eq_mul]; ring
  have hD : ratMatBitSize (penalizedCoupledOptimistic P κ).D =
      ratMatBitSize P.B + 3 * Fintype.card μ_c + ratMatBitSize P.D + 3 * Fintype.card μ_l +
        3 * Fintype.card ι_y + 3 := by
    simp only [ratMatBitSize_def, penalizedCoupledOptimistic_def, Fintype.sum_sum_type,
      Fintype.card_unique, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
      ratEntryBitSize_zero, ratEntryBitSize_one, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, smul_eq_mul]; ring
  have hd : ratVecBitSize (penalizedCoupledOptimistic P κ).d =
      ratVecBitSize P.d + ratEntryBitSize κ := by
    simp only [ratVecBitSize_def, penalizedCoupledOptimistic_d, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton]
  have hf : ratVecBitSize (penalizedCoupledOptimistic P κ).f = ratVecBitSize P.f + 3 := by
    simp only [ratVecBitSize_def, penalizedCoupledOptimistic_f, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton, ratEntryBitSize_zero]
  have hb : ratVecBitSize (penalizedCoupledOptimistic P κ).b =
      ratVecBitSize P.a + ratVecBitSize P.b + 3 := by
    simp only [ratVecBitSize_def, penalizedCoupledOptimistic_b, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton, ratEntryBitSize_zero]
  have hsq : P.bitSize ≤ P.bitSize ^ 2 := Nat.le_self_pow (by omega) P.bitSize
  rw [(penalizedCoupledOptimistic P κ).bitSize_def, hC, hD, hd, hf, hb]
  simp only [Fintype.card_sum, Fintype.card_unique, penalizedCoupledOptimistic_G,
    penalizedCoupledOptimistic_g, penalizedCoupledOptimistic_c]
  omega

/-- Under standing assumption (i), uncoupled objective lower boundedness on `P`, and `κ ≥ 0`,
the penalized upper-level objective `(penalizedCoupledOptimistic P κ).toReal.objective` is bounded
below on `upperSet`. -/
theorem penalizedCoupledOptimistic_bddBelow {ι_x ι_y μ_u μ_c μ_l : Type*}
    [Fintype ι_x] [Fintype ι_y] [Finite μ_c]
    {P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ}
    (h1 : ∀ x ∈ P.toReal.upperSet,
      (P.toReal.lowerFeasible x).Nonempty ∧ IsCompact (P.toReal.lowerFeasible x))
    (hunc : ∃ M : ℝ, ∀ x ∈ P.toReal.upperSet, ∀ y ∈ P.toReal.lowerArgmin x,
      M ≤ P.toReal.c ⬝ᵥ x + P.toReal.d ⬝ᵥ y)
    {κ : ℚ} (hκ : 0 ≤ κ) :
    BddBelow ((penalizedCoupledOptimistic P κ).toReal.objective ''
      (penalizedCoupledOptimistic P κ).toReal.upperSet) := by
  cases nonempty_fintype μ_c
  rw [penalizedCoupledOptimistic_toReal]
  have hκ_R : (0 : ℝ) ≤ (κ : ℝ) := Rat.cast_nonneg.mpr hκ
  obtain ⟨M, hM⟩ := hunc
  refine ⟨M, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hLF := h1 x hx
  obtain ⟨_, y, hy, hobj⟩ :=
    penalizedCoupledOptimistic_isFeasible_of_isCompact hκ_R hx hLF.1 hLF.2
  rw [hobj]
  have h1 := hM x hx y hy
  have h2 : 0 ≤ (κ : ℝ) * couplingViolation P.toReal x y :=
    mul_nonneg hκ_R (couplingViolation_nonneg P.toReal x y)
  linarith

end BitSizeAndBdd

end Papers.arxiv_2503_01563

end
