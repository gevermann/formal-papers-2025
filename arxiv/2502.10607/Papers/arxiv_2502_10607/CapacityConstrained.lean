module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kaiwen Shi,
"Time-parameterized Optimal Transport", arXiv:2502.10607,
https://arxiv.org/abs/2502.10607. Original paper copyright (c) 2025 Kaiwen Shi,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See
Papers/arxiv_2502_10607/README.md. -/

public import Papers.arxiv_2502_10607.KantorovichScaling

/-!
# Time-Parameterized Optimal Transport with Capacity Constraints

This module formalizes Section 5 of Kaiwen Shi, *Time-parameterized Optimal Transport*
(`arXiv:2502.10607`), covering general time-parameterized capacity-constrained optimal transport,
row and column capacity necessity, the constant-cost and constant-capacity cumulative formulation,
the worked mine–warehouse problem, Kantorovich relaxation and existence results, and the
uniform-in-time reformulation with ambient dimension reduction. All declarations are scoped in
`namespace Papers.arxiv_2502_10607`.

## Main declarations

- `timeCapPlanSet`, `mem_timeCapPlanSet_iff`, `mem_timeCapPlanSet_iff_mulVec_one`,
  `sum_mem_transportPolytope_of_mem_timeCapPlanSet`,
  `mulVec_one_nonneg_and_le_of_mem_timeCapPlanSet`,
  `transpose_mulVec_one_nonneg_and_le_of_mem_timeCapPlanSet`,
  `sum_mulVec_one_le_of_mem_timeCapPlanSet`,
  `sum_transpose_mulVec_one_le_of_mem_timeCapPlanSet`, `isCompact_timeCapPlanSet`,
  `convex_timeCapPlanSet`, `timeCapValue`, `exists_isMinOn_timeCapPlanSet_iff_nonempty`,
  `isLeast_image_timeCapPlanSet`.
- `le_sum_sum_row_of_mem_timeCapPlanSet`, `le_sum_sum_col_of_mem_timeCapPlanSet`,
  `exists_pos_row_sum_of_nonempty_timeCapPlanSet`,
  `timeCapPlanSet_eq_empty_of_pos_row_of_sum_eq_zero`,
  `exists_pos_col_sum_of_nonempty_timeCapPlanSet`,
  `timeCapPlanSet_eq_empty_of_pos_col_of_sum_eq_zero`,
  `exists_isWeightVec_sum_row_eq_zero_and_nonempty_timeCapPlanSet`,
  `exists_isWeightVec_pos_capacity_timeCapPlanSet_eq_empty`.
- `capTransportPolytope`, `mem_capTransportPolytope_iff`,
  `mem_capTransportPolytope_iff_le_natCast_mul`, `isCompact_capTransportPolytope`,
  `convex_capTransportPolytope`, `capKantorovichValue`, `inner_sum_eq_sum_sum_mul`,
  `image_sum_inner_timeCapPlanSet_const_eq`, `timeCapValue_const_eq_capKantorovichValue`,
  `isMinOn_timeCapPlanSet_const_iff_isMinOn_capTransportPolytope`.
- `mineSupply`, `warehouseDemand`, `mineWarehouseCost`, `mineWarehouseCap`,
  `mineWarehouseDayOne`, `mineWarehouseDayTwo`, `mineWarehouseTotal`,
  `mineWarehouseSeq_mem_timeCapPlanSet`, `isMinOn_mineWarehouseTotal`,
  `capKantorovichValue_mineWarehouse`, `exists_ne_mineWarehouseSeq_mem_and_isMinOn`,
  `exists_isWeightVec_kantorovichValue_lt_capKantorovichValue`.
- `capTransportPolytope_subset_transportPolytope`, `kantorovichValue_le_capKantorovichValue`,
  `inner_le_of_isMinOn_transportPolytope_of_mem_capTransportPolytope`,
  `exists_pos_mem_capTransportPolytope_of_pos`,
  `exists_pos_isMinOn_capTransportPolytope_and_value_eq`,
  `eq_of_isMinOn_capTransportPolytope_of_unique`,
  `exists_isMinOn_capTransportPolytope_iff_nonempty`,
  `const_inv_smul_vecMulVec_mem_of_inv_mul_le`,
  `const_inv_smul_vecMulVec_mem_of_vecMulVec_le`.
- `unifCapTransportPolytope`, `mem_unifCapTransportPolytope_iff`,
  `unifCapTransportPolytope_subset_capTransportPolytope`, `timeAverage_bounds_and_sum_and_inner`,
  `unifCapTransportPolytope_eq_capTransportPolytope_of_pos`,
  `unifCapTransportPolytope_eq_capTransportPolytope_of_nonneg`,
  `sInf_image_inner_capTransportPolytope_eq_unif_of_pos`,
  `sInf_image_inner_capTransportPolytope_eq_unif_of_nonneg`, `finrank_fin_fun_matrix`,
  `finrank_matrix_real`.

## Source correspondence

- Section 5:
  - Problem statement and step marginals (Section 5.1): `timeCapPlanSet`,
    `sum_mulVec_one_le_of_mem_timeCapPlanSet`,
    `sum_transpose_mulVec_one_le_of_mem_timeCapPlanSet`, `timeCapValue`,
    `exists_isMinOn_timeCapPlanSet`.
  - Source/sink capacity necessity lemma (Section 5.1):
    `timeCapPlanSet_eq_empty_of_pos_row_of_sum_eq_zero`,
    `timeCapPlanSet_eq_empty_of_pos_col_of_sum_eq_zero`,
    `exists_isWeightVec_sum_row_eq_zero_and_nonempty_timeCapPlanSet`,
    `exists_isWeightVec_pos_capacity_timeCapPlanSet_eq_empty`.
  - Constant cost and capacity (Section 5.2): `capTransportPolytope`,
    `mem_capTransportPolytope_iff_le_natCast_mul`, `capKantorovichValue`,
    `timeCapValue_const_eq_capKantorovichValue`.
  - Worked mine–warehouse problem (Section 5.2.1): `mineWarehouseSeq_mem_timeCapPlanSet`,
    `isMinOn_mineWarehouseTotal`, `capKantorovichValue_mineWarehouse`,
    `exists_ne_mineWarehouseSeq_mem_and_isMinOn`.
  - Kantorovich relaxation, free-horizon recovery, and existence (Sections 5.2.2–5.2.3):
    `kantorovichValue_le_capKantorovichValue`,
    `exists_isWeightVec_kantorovichValue_lt_capKantorovichValue`,
    `exists_pos_isMinOn_capTransportPolytope_and_value_eq`,
    `exists_isMinOn_capTransportPolytope_iff_nonempty`,
    `const_inv_smul_vecMulVec_mem_of_vecMulVec_le`.
  - Uniform-in-time reformulation and dimension reduction (Sections 5.3.1–5.3.2):
    `unifCapTransportPolytope`, `unifCapTransportPolytope_eq_capTransportPolytope_of_pos`,
    `sInf_image_inner_capTransportPolytope_eq_unif_of_pos`, `finrank_fin_fun_matrix`,
    `finrank_matrix_real`.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2502_10607

open Matrix

private lemma sum_fin_const_matrix {ι κ : Type*} (N : ℕ) (A : Matrix ι κ ℝ) :
    (∑ _ : Fin N, A) = (N : ℝ) • A := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ N A]

private lemma sum_fin_inv_smul_matrix {ι κ : Type*} {N : ℕ} (hN : 0 < N) (A : Matrix ι κ ℝ) :
    (∑ _ : Fin N, (N : ℝ)⁻¹ • A) = A := by
  rw [sum_fin_const_matrix, smul_inv_smul₀ (Nat.cast_pos.2 hN).ne']

private lemma frobenius_real_inner_smul_right {ι κ : Type*} [Fintype ι] [Fintype κ]
    (r : ℝ) (A B : Matrix ι κ ℝ) : ⟪A, r • B⟫_ℝ = r * ⟪A, B⟫_ℝ := by
  simp only [frobenius_real_inner_eq_sum_mul, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-! ### 1. General time-parameterized capacity-constrained optimal transport -/

section TimeCapPlanSet

variable {τ ι κ : Type*} [Fintype τ] [Fintype ι] [Fintype κ]

/-- Feasible time-parameterized transport sequences `γ : τ → Matrix ι κ ℝ` for capacities `M` and
cumulative marginals `a` and `b`. -/
def timeCapPlanSet (M : τ → Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) : Set (τ → Matrix ι κ ℝ) :=
  {γ | (∀ t j k, 0 ≤ γ t j k ∧ γ t j k ≤ M t j k) ∧ (∑ t, γ t).HasMarginals a b}

theorem timeCapPlanSet_def (M : τ → Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) :
    timeCapPlanSet M a b =
      {γ | (∀ t j k, 0 ≤ γ t j k ∧ γ t j k ≤ M t j k) ∧ (∑ t, γ t).HasMarginals a b} := rfl

@[simp, grind =]
theorem mem_timeCapPlanSet_iff {M γ : τ → Matrix ι κ ℝ} {a : ι → ℝ} {b : κ → ℝ} :
    γ ∈ timeCapPlanSet M a b ↔
      (∀ t j k, 0 ≤ γ t j k ∧ γ t j k ≤ M t j k) ∧ (∑ t, γ t).HasMarginals a b := Iff.rfl

private lemma transpose_mem_timeCapPlanSet {M γ : τ → Matrix ι κ ℝ} {a : ι → ℝ} {b : κ → ℝ}
    (hγ : γ ∈ timeCapPlanSet M a b) :
    (fun t ↦ (γ t)ᵀ) ∈ timeCapPlanSet (fun t ↦ (M t)ᵀ) b a := by
  obtain ⟨hbox, hmarg⟩ := hγ
  obtain ⟨hrow, hcol⟩ := (hasMarginals_def _ a b).1 hmarg
  refine ⟨fun t k j ↦ hbox t j k, (hasMarginals_def _ b a).2 ⟨fun k ↦ ?_, fun j ↦ ?_⟩⟩
  · simpa only [Matrix.sum_apply, transpose_apply] using
      (by simpa only [Matrix.sum_apply] using hcol k)
  · simpa only [Matrix.sum_apply, transpose_apply] using
      (by simpa only [Matrix.sum_apply] using hrow j)

/-- Membership in `timeCapPlanSet M a b` via `(∑ t, γ t) *ᵥ 1 = a` and
`(∑ t, γ t)ᵀ *ᵥ 1 = b`. -/
theorem mem_timeCapPlanSet_iff_mulVec_one (M γ : τ → Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) :
    γ ∈ timeCapPlanSet M a b ↔ (∀ t j k, 0 ≤ γ t j k ∧ γ t j k ≤ M t j k) ∧
      (∑ t, γ t) *ᵥ 1 = a ∧ (∑ t, γ t)ᵀ *ᵥ 1 = b := by
  rw [mem_timeCapPlanSet_iff, hasMarginals_iff_mulVec_one]

/-- `γ ∈ timeCapPlanSet M a b` iff `0 ≤ γ t j k ≤ M t j k` and
`∑ t, γ t ∈ Matrix.transportPolytope a b`. -/
theorem mem_timeCapPlanSet_iff_sum_mem_transportPolytope (M γ : τ → Matrix ι κ ℝ)
    (a : ι → ℝ) (b : κ → ℝ) :
    γ ∈ timeCapPlanSet M a b ↔
      (∀ t j k, 0 ≤ γ t j k ∧ γ t j k ≤ M t j k) ∧ (∑ t, γ t) ∈ transportPolytope a b := by
  rw [mem_timeCapPlanSet_iff, mem_transportPolytope]
  refine ⟨fun ⟨hbox, hmarg⟩ ↦ ⟨hbox, ⟨fun j k ↦ ?_, hmarg⟩⟩, fun ⟨hbox, _, hmarg⟩ ↦ ⟨hbox, hmarg⟩⟩
  rw [Matrix.sum_apply]; exact Finset.sum_nonneg fun t _ ↦ (hbox t j k).1

/-- For `γ ∈ timeCapPlanSet M a b`, `∑ t, γ t` lies in `Matrix.transportPolytope a b`. -/
theorem sum_mem_transportPolytope_of_mem_timeCapPlanSet {M γ : τ → Matrix ι κ ℝ}
    {a : ι → ℝ} {b : κ → ℝ} (hγ : γ ∈ timeCapPlanSet M a b) :
    (∑ t, γ t) ∈ transportPolytope a b :=
  ((mem_timeCapPlanSet_iff_sum_mem_transportPolytope M γ a b).1 hγ).2

/-- Each step `γ t` of `γ ∈ timeCapPlanSet M a b` belongs to the transport polytope of its
step marginals `γ t *ᵥ 1` and `(γ t)ᵀ *ᵥ 1`. -/
theorem step_mem_transportPolytope_mulVec_one {M γ : τ → Matrix ι κ ℝ}
    {a : ι → ℝ} {b : κ → ℝ} (hγ : γ ∈ timeCapPlanSet M a b) (t : τ) :
    γ t ∈ transportPolytope (γ t *ᵥ 1) ((γ t)ᵀ *ᵥ 1) :=
  (mem_transportPolytope_iff_mulVec_one (γ t) _ _).2 ⟨fun j k ↦ (hγ.1 t j k).1, rfl, rfl⟩

/-- For `γ ∈ timeCapPlanSet M a b`, `0 ≤ (γ t *ᵥ 1) j ≤ a j`. -/
theorem mulVec_one_nonneg_and_le_of_mem_timeCapPlanSet {M γ : τ → Matrix ι κ ℝ}
    {a : ι → ℝ} {b : κ → ℝ} (hγ : γ ∈ timeCapPlanSet M a b) (t : τ) (j : ι) :
    0 ≤ (γ t *ᵥ 1) j ∧ (γ t *ᵥ 1) j ≤ a j := by
  have hrow := ((hasMarginals_def (∑ s, γ s) a b).1 hγ.2).1 j
  have hstep : ∀ s, (γ s *ᵥ 1) j = ∑ k, γ s j k := fun s ↦ by
    simp only [Matrix.mulVec_apply_eq_sum, Pi.one_apply, mul_one]
  refine ⟨hstep t ▸ Finset.sum_nonneg fun k _ ↦ (hγ.1 t j k).1, ?_⟩
  rw [hstep t, ← hrow]; simp only [Matrix.sum_apply]; rw [Finset.sum_comm]
  exact Finset.single_le_sum (fun s _ ↦ Finset.sum_nonneg fun k _ ↦ (hγ.1 s j k).1)
    (Finset.mem_univ t)

/-- For `γ ∈ timeCapPlanSet M a b`, `0 ≤ ((γ t)ᵀ *ᵥ 1) k ≤ b k`. -/
theorem transpose_mulVec_one_nonneg_and_le_of_mem_timeCapPlanSet {M γ : τ → Matrix ι κ ℝ}
    {a : ι → ℝ} {b : κ → ℝ} (hγ : γ ∈ timeCapPlanSet M a b) (t : τ) (k : κ) :
    0 ≤ ((γ t)ᵀ *ᵥ 1) k ∧ ((γ t)ᵀ *ᵥ 1) k ≤ b k :=
  mulVec_one_nonneg_and_le_of_mem_timeCapPlanSet (transpose_mem_timeCapPlanSet hγ) t k

/-- Total source mass at time step `t` satisfies `∑ j, (γ t *ᵥ 1) j ≤ ∑ j, a j`. -/
theorem sum_mulVec_one_le_of_mem_timeCapPlanSet {M γ : τ → Matrix ι κ ℝ}
    {a : ι → ℝ} {b : κ → ℝ} (hγ : γ ∈ timeCapPlanSet M a b) (t : τ) :
    ∑ j, (γ t *ᵥ 1) j ≤ ∑ j, a j :=
  Finset.sum_le_sum fun j _ ↦ (mulVec_one_nonneg_and_le_of_mem_timeCapPlanSet hγ t j).2

/-- Total target mass at time step `t` satisfies `∑ k, ((γ t)ᵀ *ᵥ 1) k ≤ ∑ k, b k`. -/
theorem sum_transpose_mulVec_one_le_of_mem_timeCapPlanSet {M γ : τ → Matrix ι κ ℝ}
    {a : ι → ℝ} {b : κ → ℝ} (hγ : γ ∈ timeCapPlanSet M a b) (t : τ) :
    ∑ k, ((γ t)ᵀ *ᵥ 1) k ≤ ∑ k, b k :=
  sum_mulVec_one_le_of_mem_timeCapPlanSet (transpose_mem_timeCapPlanSet hγ) t

/-- The feasible sequence set `timeCapPlanSet M a b` is compact. -/
theorem isCompact_timeCapPlanSet (M : τ → Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) :
    IsCompact (timeCapPlanSet M a b) := by
  have hbox : IsCompact
      (Set.univ.pi fun _ : τ ↦ {P : Matrix ι κ ℝ | ∀ j k, P j k ∈ Set.Icc 0 (∑ i, a i)}) :=
    isCompact_univ_pi fun _ ↦ IsCompact.matrix (isCompact_Icc (α := ℝ))
  have h0M : IsClosed {γ : τ → Matrix ι κ ℝ | ∀ t j k, 0 ≤ γ t j k ∧ γ t j k ≤ M t j k} := by
    rw [show {γ : τ → Matrix ι κ ℝ | ∀ t j k, 0 ≤ γ t j k ∧ γ t j k ≤ M t j k} =
        ⋂ t, ⋂ j, ⋂ k, {γ | 0 ≤ γ t j k} ∩ {γ | γ t j k ≤ M t j k} by ext; simp]
    exact isClosed_iInter fun t ↦ isClosed_iInter fun j ↦ isClosed_iInter fun k ↦
      (isClosed_le (f := fun _ ↦ (0 : ℝ)) (g := fun γ : τ → Matrix ι κ ℝ ↦ γ t j k)
        continuous_const (by fun_prop)).inter
      (isClosed_le (f := fun γ : τ → Matrix ι κ ℝ ↦ γ t j k) (g := fun _ ↦ M t j k)
        (by fun_prop) continuous_const)
  have hclosed : IsClosed (timeCapPlanSet M a b) := by
    rw [show timeCapPlanSet M a b = {γ | ∀ t j k, 0 ≤ γ t j k ∧ γ t j k ≤ M t j k} ∩
        ((fun γ : τ → Matrix ι κ ℝ ↦ ∑ t, γ t) ⁻¹' transportPolytope a b) by
      ext γ; exact mem_timeCapPlanSet_iff_sum_mem_transportPolytope M γ a b]
    exact h0M.inter ((isCompact_transportPolytope a b).isClosed.preimage (by fun_prop))
  refine hbox.of_isClosed_subset hclosed fun γ hγ t _ j k ↦ ⟨(hγ.1 t j k).1, ?_⟩
  have hS0 := (mem_transportPolytope.1 (sum_mem_transportPolytope_of_mem_timeCapPlanSet hγ)).1
  have ha0 : ∀ i, 0 ≤ a i := fun i ↦
    ((hasMarginals_def _ a b).1 hγ.2).1 i ▸ Finset.sum_nonneg fun k' _ ↦ hS0 i k'
  exact (Finset.single_le_sum (fun s _ ↦ (hγ.1 s j k).1) (Finset.mem_univ t)).trans
    (((Matrix.sum_apply j k Finset.univ γ).symm.trans_le (hγ.2.apply_le hS0 j k).1).trans
      (Finset.single_le_sum (fun i _ ↦ ha0 i) (Finset.mem_univ j)))

/-- The feasible sequence set `timeCapPlanSet M a b` is convex. -/
theorem convex_timeCapPlanSet (M : τ → Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) :
    Convex ℝ (timeCapPlanSet M a b) := by
  intro γ₁ h₁ γ₂ h₂ u v hu hv huv
  rw [mem_timeCapPlanSet_iff_sum_mem_transportPolytope] at h₁ h₂ ⊢
  refine ⟨fun t j k ↦ ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact ⟨add_nonneg (mul_nonneg hu (h₁.1 t j k).1) (mul_nonneg hv (h₂.1 t j k).1),
      (add_le_add (mul_le_mul_of_nonneg_left (h₁.1 t j k).2 hu)
        (mul_le_mul_of_nonneg_left (h₂.1 t j k).2 hv)).trans_eq
        ((add_mul u v (M t j k)).symm.trans (by rw [huv, one_mul]))⟩
  · rw [show (∑ t, (u • γ₁ + v • γ₂) t) = u • ∑ t, γ₁ t + v • ∑ t, γ₂ t by
      simp [Finset.sum_add_distrib, ← Finset.smul_sum]]
    exact convex_transportPolytope a b h₁.2 h₂.2 hu hv huv

/-- Optimal objective value `inf_{γ ∈ timeCapPlanSet M a b} ∑ t, ⟪C t, γ t⟫_ℝ`. -/
def timeCapValue (C M : τ → Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) : ℝ :=
  sInf ((fun γ : τ → Matrix ι κ ℝ ↦ ∑ t, ⟪C t, γ t⟫_ℝ) '' timeCapPlanSet M a b)

theorem timeCapValue_def (C M : τ → Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) :
    timeCapValue C M a b =
      sInf ((fun γ : τ → Matrix ι κ ℝ ↦ ∑ t, ⟪C t, γ t⟫_ℝ) '' timeCapPlanSet M a b) := rfl

private lemma continuous_sum_inner (C : τ → Matrix ι κ ℝ) :
    Continuous fun γ : τ → Matrix ι κ ℝ ↦ ∑ t, ⟪C t, γ t⟫_ℝ := by
  simp only [frobenius_real_inner_eq_sum_mul]; fun_prop

/-- The image `(fun γ ↦ ∑ t, ⟪C t, γ t⟫_ℝ) '' timeCapPlanSet M a b` is bounded below. -/
theorem bddBelow_image_sum_inner_timeCapPlanSet (C M : τ → Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) :
    BddBelow ((fun γ : τ → Matrix ι κ ℝ ↦ ∑ t, ⟪C t, γ t⟫_ℝ) '' timeCapPlanSet M a b) :=
  ((isCompact_timeCapPlanSet M a b).image (continuous_sum_inner C)).bddBelow

/-- Whenever `timeCapPlanSet M a b` is nonempty, an optimal sequence exists. -/
theorem exists_isMinOn_timeCapPlanSet (C : τ → Matrix ι κ ℝ) {M : τ → Matrix ι κ ℝ}
    {a : ι → ℝ} {b : κ → ℝ} (h : (timeCapPlanSet M a b).Nonempty) :
    ∃ γ ∈ timeCapPlanSet M a b,
      IsMinOn (fun η : τ → Matrix ι κ ℝ ↦ ∑ t, ⟪C t, η t⟫_ℝ) (timeCapPlanSet M a b) γ :=
  (isCompact_timeCapPlanSet M a b).exists_isMinOn h (continuous_sum_inner C).continuousOn

/-- An optimal sequence on `timeCapPlanSet M a b` exists iff it is nonempty. -/
theorem exists_isMinOn_timeCapPlanSet_iff_nonempty (C M : τ → Matrix ι κ ℝ)
    (a : ι → ℝ) (b : κ → ℝ) :
    (∃ γ ∈ timeCapPlanSet M a b,
        IsMinOn (fun η : τ → Matrix ι κ ℝ ↦ ∑ t, ⟪C t, η t⟫_ℝ) (timeCapPlanSet M a b) γ) ↔
      (timeCapPlanSet M a b).Nonempty :=
  ⟨fun ⟨γ, hγ, _⟩ ↦ ⟨γ, hγ⟩, exists_isMinOn_timeCapPlanSet C⟩

/-- When `timeCapPlanSet M a b` is nonempty, `timeCapValue C M a b` is the least
objective value on `timeCapPlanSet M a b`. -/
theorem isLeast_image_timeCapPlanSet (C : τ → Matrix ι κ ℝ) {M : τ → Matrix ι κ ℝ}
    {a : ι → ℝ} {b : κ → ℝ} (h : (timeCapPlanSet M a b).Nonempty) :
    IsLeast ((fun η : τ → Matrix ι κ ℝ ↦ ∑ t, ⟪C t, η t⟫_ℝ) '' timeCapPlanSet M a b)
      (timeCapValue C M a b) := by
  obtain ⟨γ, hγ, hmin⟩ := exists_isMinOn_timeCapPlanSet C h
  have hleast : IsLeast ((fun η : τ → Matrix ι κ ℝ ↦ ∑ t, ⟪C t, η t⟫_ℝ) '' timeCapPlanSet M a b)
      (∑ t, ⟪C t, γ t⟫_ℝ) :=
    ⟨⟨γ, hγ, rfl⟩, by rintro _ ⟨η, hη, rfl⟩; exact isMinOn_iff.1 hmin η hη⟩
  rwa [timeCapValue_def, hleast.csInf_eq]

end TimeCapPlanSet

/-! ### 2. Row and column capacity necessity and sufficiency sharpness -/

section CapacityNecessity

variable {τ ι κ : Type*} [Fintype τ] [Fintype ι] [Fintype κ]

/-- **Cumulative row capacity bound.** For `γ ∈ timeCapPlanSet M a b`,
`a j ≤ ∑ t, ∑ k, M t j k`. -/
theorem le_sum_sum_row_of_mem_timeCapPlanSet {M γ : τ → Matrix ι κ ℝ} {a : ι → ℝ} {b : κ → ℝ}
    (hγ : γ ∈ timeCapPlanSet M a b) (j : ι) : a j ≤ ∑ t, ∑ k, M t j k := by
  rw [← ((hasMarginals_def (∑ t, γ t) a b).1 hγ.2).1 j]; simp only [Matrix.sum_apply]
  rw [Finset.sum_comm]; exact Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun k _ ↦ (hγ.1 t j k).2

/-- **Cumulative column capacity bound.** For `γ ∈ timeCapPlanSet M a b`,
`b k ≤ ∑ t, ∑ j, M t j k`. -/
theorem le_sum_sum_col_of_mem_timeCapPlanSet {M γ : τ → Matrix ι κ ℝ} {a : ι → ℝ} {b : κ → ℝ}
    (hγ : γ ∈ timeCapPlanSet M a b) (k : κ) : b k ≤ ∑ t, ∑ j, M t j k :=
  le_sum_sum_row_of_mem_timeCapPlanSet (transpose_mem_timeCapPlanSet hγ) k

/-- **Source row capacity necessity.** If `timeCapPlanSet M a b` is nonempty and `0 < a j`,
then `0 < ∑ k, M t j k` for at least one step `t`. -/
theorem exists_pos_row_sum_of_nonempty_timeCapPlanSet {M : τ → Matrix ι κ ℝ}
    {a : ι → ℝ} {b : κ → ℝ} (hne : (timeCapPlanSet M a b).Nonempty) {j : ι} (haj : 0 < a j) :
    ∃ t, 0 < ∑ k, M t j k := by
  obtain ⟨γ, hγ⟩ := hne
  have hlt : 0 < ∑ t, ∑ k, M t j k := haj.trans_le (le_sum_sum_row_of_mem_timeCapPlanSet hγ j)
  by_contra h; push Not at h; exact (hlt.trans_le (Finset.sum_nonpos fun t _ ↦ h t)).false

/-- **Infeasibility under zero source capacity.** If `0 < a j` and `∑ k, M t j k = 0` for all `t`,
then `timeCapPlanSet M a b = ∅`. -/
theorem timeCapPlanSet_eq_empty_of_pos_row_of_sum_eq_zero {M : τ → Matrix ι κ ℝ}
    {a : ι → ℝ} {b : κ → ℝ} {j : ι} (haj : 0 < a j) (hM : ∀ t, ∑ k, M t j k = 0) :
    timeCapPlanSet M a b = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun γ hγ ↦ by
    obtain ⟨t, ht⟩ := exists_pos_row_sum_of_nonempty_timeCapPlanSet ⟨γ, hγ⟩ haj
    exact ht.ne' (hM t)

/-- **Sink column capacity necessity.** If `timeCapPlanSet M a b` is nonempty and `0 < b k`,
then `0 < ∑ j, M t j k` for at least one step `t`. -/
theorem exists_pos_col_sum_of_nonempty_timeCapPlanSet {M : τ → Matrix ι κ ℝ}
    {a : ι → ℝ} {b : κ → ℝ} (hne : (timeCapPlanSet M a b).Nonempty) {k : κ} (hbk : 0 < b k) :
    ∃ t, 0 < ∑ j, M t j k :=
  let ⟨_, hγ⟩ := hne
  exists_pos_row_sum_of_nonempty_timeCapPlanSet ⟨_, transpose_mem_timeCapPlanSet hγ⟩ hbk

/-- **Infeasibility under zero sink capacity.** If `0 < b k` and `∑ j, M t j k = 0` for all `t`,
then `timeCapPlanSet M a b = ∅`. -/
theorem timeCapPlanSet_eq_empty_of_pos_col_of_sum_eq_zero {M : τ → Matrix ι κ ℝ}
    {a : ι → ℝ} {b : κ → ℝ} {k : κ} (hbk : 0 < b k) (hM : ∀ t, ∑ j, M t j k = 0) :
    timeCapPlanSet M a b = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun γ hγ ↦ by
    obtain ⟨t, ht⟩ := exists_pos_col_sum_of_nonempty_timeCapPlanSet ⟨γ, hγ⟩ hbk
    exact ht.ne' (hM t)

private lemma isWeightVec_zero_one : MeasureTheory.IsWeightVec (![0, 1] : Fin 2 → ℝ) :=
  (MeasureTheory.isWeightVec_iff _).2
    ⟨fun i ↦ by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]⟩

private lemma isWeightVec_half_half : MeasureTheory.IsWeightVec (![1 / 2, 1 / 2] : Fin 2 → ℝ) :=
  (MeasureTheory.isWeightVec_iff _).2
    ⟨fun i ↦ by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩

/-- **Sharpness of `0 < a j` for probability weight vectors.** On `Fin 2` over two steps, there
exist probability weight vectors `a` and `b` and nonnegative capacities `M` with
`∑ k, M t 0 k = 0` for all `t`, yet `timeCapPlanSet M a b` is nonempty. -/
theorem exists_isWeightVec_sum_row_eq_zero_and_nonempty_timeCapPlanSet :
    ∃ (a b : Fin 2 → ℝ) (M : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      MeasureTheory.IsWeightVec a ∧ MeasureTheory.IsWeightVec b ∧
        (∀ t j k, 0 ≤ M t j k) ∧ (∀ t, ∑ k, M t 0 k = 0) ∧ (timeCapPlanSet M a b).Nonempty := by
  refine ⟨![0, 1], ![0, 1], fun _ ↦ of ![![0, 0], ![0, 1]], isWeightVec_zero_one,
    isWeightVec_zero_one, fun _ j k ↦ by fin_cases j <;> fin_cases k <;> norm_num,
    fun _ ↦ by simp [Fin.sum_univ_two], ⟨fun _ ↦ of ![![0, 0], ![0, 1 / 2]], ?_⟩⟩
  rw [mem_timeCapPlanSet_iff, hasMarginals_def, sum_fin_const_matrix]
  exact ⟨fun _ j k ↦ by fin_cases j <;> fin_cases k <;> norm_num,
    fun i ↦ by fin_cases i <;> simp [Fin.sum_univ_two],
    fun j ↦ by fin_cases j <;> simp [Fin.sum_univ_two]⟩

/-- **Insufficiency of positive row and column capacities.** On `Fin 2` over two steps, there exist
strictly positive probability weight vectors `a` and `b` and strictly positive capacities `M` (so
all row and column sums are positive at every step) with `timeCapPlanSet M a b = ∅`. -/
theorem exists_isWeightVec_pos_capacity_timeCapPlanSet_eq_empty :
    ∃ (a b : Fin 2 → ℝ) (M : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      MeasureTheory.IsWeightVec a ∧ MeasureTheory.IsWeightVec b ∧
        (∀ j, 0 < a j) ∧ (∀ k, 0 < b k) ∧ (∀ t j k, 0 < M t j k) ∧
        (∀ j t, 0 < ∑ k, M t j k) ∧ (∀ k t, 0 < ∑ j, M t j k) ∧
        timeCapPlanSet M a b = ∅ := by
  refine ⟨![1 / 2, 1 / 2], ![1 / 2, 1 / 2], fun _ ↦ of ![![1 / 10, 1 / 10], ![1 / 10, 1 / 10]],
    isWeightVec_half_half, isWeightVec_half_half,
    fun j ↦ by fin_cases j <;> norm_num, fun k ↦ by fin_cases k <;> norm_num,
    fun _ j k ↦ by fin_cases j <;> fin_cases k <;> norm_num,
    fun j _ ↦ by fin_cases j <;> simp [Fin.sum_univ_two],
    fun k _ ↦ by fin_cases k <;> simp [Fin.sum_univ_two],
    Set.eq_empty_iff_forall_notMem.2 fun γ hγ ↦ ?_⟩
  have hle := le_sum_sum_row_of_mem_timeCapPlanSet hγ 0
  simp only [Fin.sum_univ_two, of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hle
  norm_num at hle

end CapacityNecessity

/-! ### 3. Constant-cost and constant-capacity cumulative formulation -/

section ConstantCostCapacity

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Cumulative capacity-constrained transport polytope `U_M(a, b)` over `N` steps with constant
per-step capacity `M`. -/
def capTransportPolytope (N : ℕ) (M : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) : Set (Matrix ι κ ℝ) :=
  {F | F ∈ transportPolytope a b ∧
    ∃ γ : Fin N → Matrix ι κ ℝ, F = ∑ i, γ i ∧ ∀ i j k, 0 ≤ γ i j k ∧ γ i j k ≤ M j k}

theorem capTransportPolytope_def (N : ℕ) (M : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) :
    capTransportPolytope N M a b = {F | F ∈ transportPolytope a b ∧
      ∃ γ : Fin N → Matrix ι κ ℝ, F = ∑ i, γ i ∧ ∀ i j k, 0 ≤ γ i j k ∧ γ i j k ≤ M j k} := rfl

@[simp, grind =]
theorem mem_capTransportPolytope_iff {N : ℕ} {M F : Matrix ι κ ℝ} {a : ι → ℝ} {b : κ → ℝ} :
    F ∈ capTransportPolytope N M a b ↔ F ∈ transportPolytope a b ∧
      ∃ γ : Fin N → Matrix ι κ ℝ, F = ∑ i, γ i ∧ ∀ i j k, 0 ≤ γ i j k ∧ γ i j k ≤ M j k := Iff.rfl

/-- `capTransportPolytope N M a b` is the image under `γ ↦ ∑ i, γ i` of
`timeCapPlanSet (fun _ : Fin N ↦ M) a b`. -/
theorem capTransportPolytope_eq_image_sum_timeCapPlanSet (N : ℕ) (M : Matrix ι κ ℝ)
    (a : ι → ℝ) (b : κ → ℝ) :
    capTransportPolytope N M a b =
      (fun γ : Fin N → Matrix ι κ ℝ ↦ ∑ i, γ i) '' timeCapPlanSet (fun _ : Fin N ↦ M) a b := by
  ext F; constructor
  · rintro ⟨hF, γ, rfl, hbox⟩
    exact ⟨γ, (mem_timeCapPlanSet_iff_sum_mem_transportPolytope _ γ a b).2 ⟨hbox, hF⟩, rfl⟩
  · rintro ⟨γ, hγ, rfl⟩
    rw [mem_timeCapPlanSet_iff_sum_mem_transportPolytope] at hγ; exact ⟨hγ.2, γ, rfl, hγ.1⟩

/-- **Pointwise characterization of `capTransportPolytope`.** `F` belongs to
`capTransportPolytope N M a b` iff `F ∈ Matrix.transportPolytope a b` and
`∀ j k, F j k ≤ (N : ℝ) * M j k`. -/
theorem mem_capTransportPolytope_iff_le_natCast_mul (N : ℕ) (M F : Matrix ι κ ℝ)
    (a : ι → ℝ) (b : κ → ℝ) :
    F ∈ capTransportPolytope N M a b ↔
      F ∈ transportPolytope a b ∧ ∀ j k, F j k ≤ (N : ℝ) * M j k := by
  constructor
  · rintro ⟨hF, γ, rfl, hbox⟩
    refine ⟨hF, fun j k ↦ ?_⟩; rw [Matrix.sum_apply]
    exact (Finset.sum_le_sum fun i _ ↦ (hbox i j k).2).trans_eq
      (by simp [Finset.sum_const, nsmul_eq_mul])
  · rintro ⟨hF, hle⟩
    have hF0 := (mem_transportPolytope.1 hF).1
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · refine ⟨hF, Fin.elim0, ?_, fun i ↦ i.elim0⟩
      ext j k; exact le_antisymm (by simpa using hle j k) (hF0 j k)
    · have hNpos : 0 < (N : ℝ) := Nat.cast_pos.2 hN
      refine ⟨hF, fun _ ↦ (N : ℝ)⁻¹ • F, (sum_fin_inv_smul_matrix hN F).symm, fun _ j k ↦ ?_⟩
      simp only [Matrix.smul_apply, smul_eq_mul]
      exact ⟨mul_nonneg (inv_nonneg.2 hNpos.le) (hF0 j k),
        (mul_le_mul_of_nonneg_left (hle j k) (inv_nonneg.2 hNpos.le)).trans_eq
          (inv_mul_cancel_left₀ hNpos.ne' (M j k))⟩

/-- `capTransportPolytope N M a b` is compact. -/
theorem isCompact_capTransportPolytope (N : ℕ) (M : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) :
    IsCompact (capTransportPolytope N M a b) := by
  rw [capTransportPolytope_eq_image_sum_timeCapPlanSet]
  exact (isCompact_timeCapPlanSet (fun _ : Fin N ↦ M) a b).image (by fun_prop)

/-- `capTransportPolytope N M a b` is convex. -/
theorem convex_capTransportPolytope (N : ℕ) (M : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) :
    Convex ℝ (capTransportPolytope N M a b) := by
  intro F₁ h₁ F₂ h₂ u v hu hv huv
  rw [mem_capTransportPolytope_iff_le_natCast_mul] at h₁ h₂ ⊢
  refine ⟨convex_transportPolytope a b h₁.1 h₂.1 hu hv huv, fun j k ↦ ?_⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left (h₁.2 j k) hu)
    (mul_le_mul_of_nonneg_left (h₂.2 j k) hv)).trans_eq
    ((add_mul u v _).symm.trans (by rw [huv, one_mul]))

/-- Optimal cost `inf_{F ∈ capTransportPolytope N M a b} ⟪C, F⟫_ℝ`. -/
def capKantorovichValue (N : ℕ) (C M : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) : ℝ :=
  sInf ((fun F ↦ ⟪C, F⟫_ℝ) '' capTransportPolytope N M a b)

theorem capKantorovichValue_def (N : ℕ) (C M : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) :
    capKantorovichValue N C M a b = sInf ((fun F ↦ ⟪C, F⟫_ℝ) '' capTransportPolytope N M a b) := rfl

private lemma continuous_inner_const (C : Matrix ι κ ℝ) :
    Continuous fun F : Matrix ι κ ℝ ↦ ⟪C, F⟫_ℝ := by
  simp only [frobenius_real_inner_eq_sum_mul]; fun_prop

/-- `(fun F ↦ ⟪C, F⟫_ℝ) '' capTransportPolytope N M a b` is bounded below. -/
theorem bddBelow_image_inner_capTransportPolytope (N : ℕ) (C M : Matrix ι κ ℝ)
    (a : ι → ℝ) (b : κ → ℝ) :
    BddBelow ((fun F ↦ ⟪C, F⟫_ℝ) '' capTransportPolytope N M a b) :=
  ((isCompact_capTransportPolytope N M a b).image (continuous_inner_const C)).bddBelow

/-- If `F ∈ capTransportPolytope N M a b` minimizes `Q ↦ ⟪C, Q⟫_ℝ`, then
`capKantorovichValue N C M a b = ⟪C, F⟫_ℝ`. -/
theorem capKantorovichValue_eq_of_isMinOn {N : ℕ} {C M F : Matrix ι κ ℝ}
    {a : ι → ℝ} {b : κ → ℝ} (hF : F ∈ capTransportPolytope N M a b)
    (hmin : IsMinOn (fun Q ↦ ⟪C, Q⟫_ℝ) (capTransportPolytope N M a b) F) :
    capKantorovichValue N C M a b = ⟪C, F⟫_ℝ :=
  IsLeast.csInf_eq ⟨⟨F, hF, rfl⟩, by rintro _ ⟨Q, hQ, rfl⟩; exact isMinOn_iff.1 hmin Q hQ⟩

/-- For constant cost `C` and any `γ : τ → Matrix ι κ ℝ`, `⟪C, ∑ t, γ t⟫_ℝ = ∑ t, ⟪C, γ t⟫_ℝ` and
`∑ t, ⟪C, γ t⟫_ℝ = ∑ t, ∑ j, ∑ k, C j k * γ t j k`. -/
theorem inner_sum_eq_sum_sum_mul {τ : Type*} [Fintype τ] (C : Matrix ι κ ℝ)
    (γ : τ → Matrix ι κ ℝ) :
    ⟪C, ∑ t, γ t⟫_ℝ = ∑ t, ⟪C, γ t⟫_ℝ ∧ ∑ t, ⟪C, γ t⟫_ℝ = ∑ t, ∑ j, ∑ k, C j k * γ t j k :=
  ⟨inner_sum Finset.univ γ C,
    Finset.sum_congr rfl fun t _ ↦ frobenius_real_inner_eq_sum_mul C (γ t)⟩

/-- For constant `C` and `M` over `Fin N`, the image of `γ ↦ ∑ i, ⟪C, γ i⟫_ℝ` on
`timeCapPlanSet (fun _ : Fin N ↦ M) a b` equals the image of `F ↦ ⟪C, F⟫_ℝ` on
`capTransportPolytope N M a b`. -/
theorem image_sum_inner_timeCapPlanSet_const_eq (N : ℕ) (C M : Matrix ι κ ℝ)
    (a : ι → ℝ) (b : κ → ℝ) :
    (fun γ : Fin N → Matrix ι κ ℝ ↦ ∑ i, ⟪C, γ i⟫_ℝ) ''
        timeCapPlanSet (fun _ : Fin N ↦ M) a b =
      (fun F ↦ ⟪C, F⟫_ℝ) '' capTransportPolytope N M a b := by
  rw [capTransportPolytope_eq_image_sum_timeCapPlanSet, Set.image_image]
  exact Set.image_congr fun γ _ ↦ (inner_sum Finset.univ γ C).symm

/-- Over horizon `N`, `timeCapValue (fun _ : Fin N ↦ C) (fun _ : Fin N ↦ M) a b` equals
`capKantorovichValue N C M a b`. -/
theorem timeCapValue_const_eq_capKantorovichValue (N : ℕ) (C M : Matrix ι κ ℝ)
    (a : ι → ℝ) (b : κ → ℝ) :
    timeCapValue (fun _ : Fin N ↦ C) (fun _ : Fin N ↦ M) a b = capKantorovichValue N C M a b := by
  rw [timeCapValue_def, capKantorovichValue_def, image_sum_inner_timeCapPlanSet_const_eq]

/-- `γ` minimizes `η ↦ ∑ i, ⟪C, η i⟫_ℝ` on `timeCapPlanSet (fun _ : Fin N ↦ M) a b` iff
`∑ i, γ i` minimizes `Q ↦ ⟪C, Q⟫_ℝ` on `capTransportPolytope N M a b`. -/
theorem isMinOn_timeCapPlanSet_const_iff_isMinOn_capTransportPolytope (N : ℕ)
    (C M : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) (γ : Fin N → Matrix ι κ ℝ) :
    IsMinOn (fun η : Fin N → Matrix ι κ ℝ ↦ ∑ i, ⟪C, η i⟫_ℝ)
        (timeCapPlanSet (fun _ : Fin N ↦ M) a b) γ ↔
      IsMinOn (fun Q ↦ ⟪C, Q⟫_ℝ) (capTransportPolytope N M a b) (∑ i, γ i) := by
  rw [isMinOn_iff, isMinOn_iff, capTransportPolytope_eq_image_sum_timeCapPlanSet,
    Set.forall_mem_image]
  simp only [inner_sum Finset.univ _ C]

end ConstantCostCapacity

/-! ### 4. Worked two-mine, two-warehouse problem and strict capacity gap -/

section MineWarehouseExample

/-- Source supply vector `![6, 8]` for the two-mine transport problem. -/
def mineSupply : Fin 2 → ℝ := ![6, 8]
theorem mineSupply_def : mineSupply = ![6, 8] := rfl
/-- Target demand vector `![4, 10]` for the two-warehouse transport problem. -/
def warehouseDemand : Fin 2 → ℝ := ![4, 10]
theorem warehouseDemand_def : warehouseDemand = ![4, 10] := rfl
/-- Per-unit transport cost matrix `Matrix.of ![![1, 4], ![3, 6]]` in the mine–warehouse problem. -/
def mineWarehouseCost : Matrix (Fin 2) (Fin 2) ℝ := of ![![1, 4], ![3, 6]]
theorem mineWarehouseCost_def : mineWarehouseCost = of ![![1, 4], ![3, 6]] := rfl
/-- Daily capacity matrix `Matrix.of ![![1, 2], ![2, 4]]` in the mine–warehouse problem. -/
def mineWarehouseCap : Matrix (Fin 2) (Fin 2) ℝ := of ![![1, 2], ![2, 4]]
theorem mineWarehouseCap_def : mineWarehouseCap = of ![![1, 2], ![2, 4]] := rfl
/-- Day-one transport plan `Matrix.of ![![1, 2], ![1, 4]]` in the mine–warehouse problem. -/
def mineWarehouseDayOne : Matrix (Fin 2) (Fin 2) ℝ := of ![![1, 2], ![1, 4]]
theorem mineWarehouseDayOne_def : mineWarehouseDayOne = of ![![1, 2], ![1, 4]] := rfl
/-- Day-two transport plan `Matrix.of ![![1, 2], ![1, 2]]` in the mine–warehouse problem. -/
def mineWarehouseDayTwo : Matrix (Fin 2) (Fin 2) ℝ := of ![![1, 2], ![1, 2]]
theorem mineWarehouseDayTwo_def : mineWarehouseDayTwo = of ![![1, 2], ![1, 2]] := rfl
/-- Cumulative two-day plan `Matrix.of ![![2, 4], ![2, 6]]` in the mine–warehouse problem. -/
def mineWarehouseTotal : Matrix (Fin 2) (Fin 2) ℝ := of ![![2, 4], ![2, 6]]
theorem mineWarehouseTotal_def : mineWarehouseTotal = of ![![2, 4], ![2, 6]] := rfl

/-- The day-one and day-two plans sum to `mineWarehouseTotal`. -/
theorem mineWarehouseDayOne_add_dayTwo :
    mineWarehouseDayOne + mineWarehouseDayTwo = mineWarehouseTotal := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [mineWarehouseDayOne_def, mineWarehouseDayTwo_def, mineWarehouseTotal_def] <;> norm_num

/-- `![mineWarehouseDayOne, mineWarehouseDayTwo]` is feasible for the two-day
mine–warehouse problem. -/
theorem mineWarehouseSeq_mem_timeCapPlanSet :
    ![mineWarehouseDayOne, mineWarehouseDayTwo] ∈
      timeCapPlanSet (fun _ : Fin 2 ↦ mineWarehouseCap) mineSupply warehouseDemand := by
  rw [mem_timeCapPlanSet_iff, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mineWarehouseDayOne_add_dayTwo,
    hasMarginals_def]
  exact ⟨fun t j k ↦ by fin_cases t <;> fin_cases j <;> fin_cases k <;>
      norm_num [mineWarehouseDayOne_def, mineWarehouseDayTwo_def, mineWarehouseCap_def],
    fun i ↦ by fin_cases i <;> simp [Fin.sum_univ_two, mineWarehouseTotal_def, mineSupply_def] <;>
      norm_num,
    fun j ↦ by fin_cases j <;>
      simp [Fin.sum_univ_two, mineWarehouseTotal_def, warehouseDemand_def] <;> norm_num⟩

/-- `mineWarehouseTotal` belongs to `capTransportPolytope 2 mineWarehouseCap
mineSupply warehouseDemand`. -/
theorem mineWarehouseTotal_mem_capTransportPolytope :
    mineWarehouseTotal ∈ capTransportPolytope 2 mineWarehouseCap mineSupply warehouseDemand := by
  rw [capTransportPolytope_eq_image_sum_timeCapPlanSet]
  refine ⟨![mineWarehouseDayOne, mineWarehouseDayTwo], mineWarehouseSeq_mem_timeCapPlanSet, ?_⟩
  dsimp only; rw [Fin.sum_univ_two]; exact mineWarehouseDayOne_add_dayTwo

/-- The Frobenius cost `⟪mineWarehouseCost, mineWarehouseTotal⟫_ℝ` equals `60`. -/
theorem inner_mineWarehouseCost_total : ⟪mineWarehouseCost, mineWarehouseTotal⟫_ℝ = 60 := by
  rw [frobenius_real_inner_eq_sum_mul]
  simp [Fin.sum_univ_two, mineWarehouseCost_def, mineWarehouseTotal_def]; norm_num

private lemma inner_mineWarehouseCost_eq_sixty_of_hasMarginals {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : Q.HasMarginals mineSupply warehouseDemand) : ⟪mineWarehouseCost, Q⟫_ℝ = 60 := by
  obtain ⟨hrow, hcol⟩ := (hasMarginals_def Q mineSupply warehouseDemand).1 hQ
  have hr0 := hrow 0; have hr1 := hrow 1; have hc0 := hcol 0; have hc1 := hcol 1
  simp only [Fin.sum_univ_two, mineSupply_def, warehouseDemand_def, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hr0 hr1 hc0 hc1
  rw [frobenius_real_inner_eq_sum_mul]
  simp only [Fin.sum_univ_two, mineWarehouseCost_def, of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]; linarith

/-- `mineWarehouseTotal` minimizes `Q ↦ ⟪mineWarehouseCost, Q⟫_ℝ` on
`capTransportPolytope 2 mineWarehouseCap mineSupply warehouseDemand`. -/
theorem isMinOn_mineWarehouseTotal :
    IsMinOn (fun Q ↦ ⟪mineWarehouseCost, Q⟫_ℝ)
      (capTransportPolytope 2 mineWarehouseCap mineSupply warehouseDemand) mineWarehouseTotal :=
  isMinOn_iff.2 fun Q hQ ↦ by
    rw [inner_mineWarehouseCost_total,
      inner_mineWarehouseCost_eq_sixty_of_hasMarginals (mem_transportPolytope.1 hQ.1).2]

/-- `capKantorovichValue 2 mineWarehouseCost mineWarehouseCap mineSupply warehouseDemand`
equals `60`. -/
theorem capKantorovichValue_mineWarehouse :
    capKantorovichValue 2 mineWarehouseCost mineWarehouseCap mineSupply warehouseDemand = 60 :=
  (capKantorovichValue_eq_of_isMinOn mineWarehouseTotal_mem_capTransportPolytope
    isMinOn_mineWarehouseTotal).trans inner_mineWarehouseCost_total

/-- **Non-uniqueness of optimal daily transport plans.** A distinct feasible two-day sequence sums
to `mineWarehouseTotal` and also minimizes the two-day objective. -/
theorem exists_ne_mineWarehouseSeq_mem_and_isMinOn :
    ∃ γ ∈ timeCapPlanSet (fun _ : Fin 2 ↦ mineWarehouseCap) mineSupply warehouseDemand,
      γ ≠ ![mineWarehouseDayOne, mineWarehouseDayTwo] ∧ ∑ i, γ i = mineWarehouseTotal ∧
        IsMinOn (fun η : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ ↦ ∑ i, ⟪mineWarehouseCost, η i⟫_ℝ)
          (timeCapPlanSet (fun _ : Fin 2 ↦ mineWarehouseCap) mineSupply warehouseDemand) γ := by
  let γ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ of ![![1, 2], ![1, 3]]
  have hsum : ∑ i, γ i = mineWarehouseTotal := by
    rw [sum_fin_const_matrix]; ext i j
    fin_cases i <;> fin_cases j <;> simp [mineWarehouseTotal_def] <;> norm_num
  have hmem : γ ∈ timeCapPlanSet (fun _ : Fin 2 ↦ mineWarehouseCap) mineSupply warehouseDemand := by
    rw [mem_timeCapPlanSet_iff_sum_mem_transportPolytope, hsum]
    exact ⟨fun _ j k ↦ by fin_cases j <;> fin_cases k <;> norm_num [γ, mineWarehouseCap_def],
      mineWarehouseTotal_mem_capTransportPolytope.1⟩
  refine ⟨γ, hmem, fun heq ↦ ?_, hsum, ?_⟩
  · have h0 := congrArg (fun η : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ ↦ η 0 1 1) heq
    simp [γ, mineWarehouseDayOne_def] at h0
  · rw [isMinOn_timeCapPlanSet_const_iff_isMinOn_capTransportPolytope 2
      mineWarehouseCost mineWarehouseCap mineSupply warehouseDemand γ, hsum]
    exact isMinOn_mineWarehouseTotal

/-- **Strict gap between unconstrained and capacity-constrained Kantorovich values.** On `Fin 2`
over two steps, there exist probability weight vectors `a` and `b`, cost `C`, and capacity `M` with
`(capTransportPolytope 2 M a b).Nonempty` and
`kantorovichValue C a b < capKantorovichValue 2 C M a b`. -/
theorem exists_isWeightVec_kantorovichValue_lt_capKantorovichValue :
    ∃ (a b : Fin 2 → ℝ) (C M : Matrix (Fin 2) (Fin 2) ℝ),
      MeasureTheory.IsWeightVec a ∧ MeasureTheory.IsWeightVec b ∧
        (capTransportPolytope 2 M a b).Nonempty ∧
        kantorovichValue C a b < capKantorovichValue 2 C M a b := by
  let a : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let C : Matrix (Fin 2) (Fin 2) ℝ := of ![![0, 1], ![1, 0]]
  let M : Matrix (Fin 2) (Fin 2) ℝ := of ![![1 / 8, 1 / 4], ![1 / 4, 1 / 8]]
  let Fdag : Matrix (Fin 2) (Fin 2) ℝ := of ![![1 / 4, 1 / 4], ![1 / 4, 1 / 4]]
  have hFdag : Fdag ∈ capTransportPolytope 2 M a a := by
    rw [mem_capTransportPolytope_iff_le_natCast_mul, mem_transportPolytope, hasMarginals_def]
    exact ⟨⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [Fdag],
      fun i ↦ by fin_cases i <;> simp [Fdag, a, Fin.sum_univ_two] <;> norm_num,
      fun j ↦ by fin_cases j <;> simp [Fdag, a, Fin.sum_univ_two] <;> norm_num⟩,
      fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [Fdag, M]⟩
  have hne : (capTransportPolytope 2 M a a).Nonempty := ⟨Fdag, hFdag⟩
  have hP0 : mongePlan a id ∈ transportPolytope a a :=
    (mongePlan_mem_transportPolytope_iff isWeightVec_half_half.nonneg a id).2 fun j ↦ by
      classical rw [Finset.sum_filter]; simp [a]
  have hkant_le : kantorovichValue C a a ≤ 0 :=
    (kantorovichValue_le_sum_of_mongePlan_mem C hP0).trans_eq (by simp [C, Fin.sum_univ_two])
  have hcap_ge : (1 / 2 : ℝ) ≤ capKantorovichValue 2 C M a a := by
    refine le_csInf (hne.image _) ?_; rintro _ ⟨Q, hQ, rfl⟩; dsimp only
    rw [mem_capTransportPolytope_iff_le_natCast_mul] at hQ
    obtain ⟨hrow, _⟩ := (hasMarginals_def Q a a).1 (mem_transportPolytope.1 hQ.1).2
    have hr0 := hrow 0; have hr1 := hrow 1; have hc00 := hQ.2 0 0; have hc11 := hQ.2 1 1
    simp only [Fin.sum_univ_two, a, M, of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hr0 hr1 hc00 hc11
    rw [frobenius_real_inner_eq_sum_mul]
    simp only [Fin.sum_univ_two, C, of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
  exact ⟨a, a, C, M, isWeightVec_half_half, isWeightVec_half_half, hne, by linarith⟩

end MineWarehouseExample

/-! ### 5. Kantorovich relaxation bound, free-horizon recovery, and existence -/

section RelaxationAndExistence

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Every plan in `capTransportPolytope N M a b` belongs to `Matrix.transportPolytope a b`. -/
theorem capTransportPolytope_subset_transportPolytope (N : ℕ) (M : Matrix ι κ ℝ)
    (a : ι → ℝ) (b : κ → ℝ) : capTransportPolytope N M a b ⊆ transportPolytope a b :=
  fun _ hF ↦ hF.1

/-- Whenever `capTransportPolytope N M a b` is nonempty, `kantorovichValue C a b` is at most
`capKantorovichValue N C M a b`. -/
theorem kantorovichValue_le_capKantorovichValue {N : ℕ} (C : Matrix ι κ ℝ) {M : Matrix ι κ ℝ}
    {a : ι → ℝ} {b : κ → ℝ} (hne : (capTransportPolytope N M a b).Nonempty) :
    kantorovichValue C a b ≤ capKantorovichValue N C M a b :=
  csInf_le_csInf (bddBelow_image_inner_transportPolytope C a b) (hne.image _)
    (Set.image_mono (capTransportPolytope_subset_transportPolytope N M a b))

/-- If `Fstar` minimizes `Q ↦ ⟪C, Q⟫_ℝ` on `Matrix.transportPolytope a b` and
`Fdag ∈ capTransportPolytope N M a b`, then `⟪C, Fstar⟫_ℝ ≤ ⟪C, Fdag⟫_ℝ`. -/
theorem inner_le_of_isMinOn_transportPolytope_of_mem_capTransportPolytope {N : ℕ}
    {C M Fstar Fdag : Matrix ι κ ℝ} {a : ι → ℝ} {b : κ → ℝ}
    (hmin : IsMinOn (fun Q ↦ ⟪C, Q⟫_ℝ) (transportPolytope a b) Fstar)
    (hFdag : Fdag ∈ capTransportPolytope N M a b) : ⟪C, Fstar⟫_ℝ ≤ ⟪C, Fdag⟫_ℝ :=
  isMinOn_iff.1 hmin Fdag hFdag.1

/-- **Free-horizon feasibility under positive capacities.** If `0 < M j k` for all `j`, `k` and
`Fstar ∈ Matrix.transportPolytope a b`, there exists `N > 0` with
`fun _ : Fin N ↦ (N : ℝ)⁻¹ • Fstar ∈ timeCapPlanSet (fun _ : Fin N ↦ M) a b` and
`Fstar ∈ capTransportPolytope N M a b`. -/
theorem exists_pos_mem_capTransportPolytope_of_pos {M Fstar : Matrix ι κ ℝ}
    {a : ι → ℝ} {b : κ → ℝ} (hM : ∀ j k, 0 < M j k) (hF : Fstar ∈ transportPolytope a b) :
    ∃ N : ℕ, 0 < N ∧
      (fun _ : Fin N ↦ (N : ℝ)⁻¹ • Fstar) ∈ timeCapPlanSet (fun _ : Fin N ↦ M) a b ∧
      Fstar ∈ capTransportPolytope N M a b := by
  let N : ℕ := max 1 ((Finset.univ : Finset (ι × κ)).sup fun p ↦ ⌈Fstar p.1 p.2 / M p.1 p.2⌉₊)
  have hN : 0 < N := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hNpos : 0 < (N : ℝ) := Nat.cast_pos.2 hN
  have hF0 := (mem_transportPolytope.1 hF).1
  have hle : ∀ j k, Fstar j k ≤ (N : ℝ) * M j k := fun j k ↦ by
    have hsup : ⌈Fstar j k / M j k⌉₊ ≤ N :=
      (Finset.le_sup (f := fun p : ι × κ ↦ ⌈Fstar p.1 p.2 / M p.1 p.2⌉₊)
        (Finset.mem_univ (j, k))).trans (le_max_right _ _)
    exact (div_le_iff₀ (hM j k)).1 ((Nat.le_ceil _).trans (Nat.cast_le.2 hsup))
  refine ⟨N, hN, ?_, (mem_capTransportPolytope_iff_le_natCast_mul N M Fstar a b).2 ⟨hF, hle⟩⟩
  rw [mem_timeCapPlanSet_iff_sum_mem_transportPolytope, sum_fin_inv_smul_matrix hN Fstar]
  refine ⟨fun _ j k ↦ ?_, hF⟩; simp only [Matrix.smul_apply, smul_eq_mul]
  exact ⟨mul_nonneg (inv_nonneg.2 hNpos.le) (hF0 j k),
    (mul_le_mul_of_nonneg_left (hle j k) (inv_nonneg.2 hNpos.le)).trans_eq
      (inv_mul_cancel_left₀ hNpos.ne' (M j k))⟩

/-- **Free-horizon optimality recovery.** If `0 < M j k` for all `j`, `k` and `Fstar` minimizes
`Q ↦ ⟪C, Q⟫_ℝ` on `Matrix.transportPolytope a b`, there exists `N > 0` such that `Fstar` belongs to
and minimizes `Q ↦ ⟪C, Q⟫_ℝ` on `capTransportPolytope N M a b`,
`capKantorovichValue N C M a b = kantorovichValue C a b`, and every constrained minimizer
`Fdag` satisfies `⟪C, Fdag⟫_ℝ = ⟪C, Fstar⟫_ℝ`. -/
theorem exists_pos_isMinOn_capTransportPolytope_and_value_eq (C : Matrix ι κ ℝ)
    {M Fstar : Matrix ι κ ℝ} {a : ι → ℝ} {b : κ → ℝ} (hM : ∀ j k, 0 < M j k)
    (hF : Fstar ∈ transportPolytope a b)
    (hmin : IsMinOn (fun Q ↦ ⟪C, Q⟫_ℝ) (transportPolytope a b) Fstar) :
    ∃ N : ℕ, 0 < N ∧ Fstar ∈ capTransportPolytope N M a b ∧
      IsMinOn (fun Q ↦ ⟪C, Q⟫_ℝ) (capTransportPolytope N M a b) Fstar ∧
      capKantorovichValue N C M a b = kantorovichValue C a b ∧
      ∀ Fdag ∈ capTransportPolytope N M a b,
        IsMinOn (fun Q ↦ ⟪C, Q⟫_ℝ) (capTransportPolytope N M a b) Fdag →
          ⟪C, Fdag⟫_ℝ = ⟪C, Fstar⟫_ℝ := by
  obtain ⟨N, hN, _, hFcap⟩ := exists_pos_mem_capTransportPolytope_of_pos hM hF
  have hmin_cap : IsMinOn (fun Q ↦ ⟪C, Q⟫_ℝ) (capTransportPolytope N M a b) Fstar :=
    isMinOn_iff.2 fun Q hQ ↦ isMinOn_iff.1 hmin Q hQ.1
  refine ⟨N, hN, hFcap, hmin_cap, (capKantorovichValue_eq_of_isMinOn hFcap hmin_cap).trans
    (kantorovichValue_eq_of_isMinOn hF hmin).symm, fun Fdag hFdag hmin_dag ↦
      le_antisymm (isMinOn_iff.1 hmin_dag Fstar hFcap)
        (inner_le_of_isMinOn_transportPolytope_of_mem_capTransportPolytope hmin hFdag)⟩

/-- If `Fstar ∈ capTransportPolytope N M a b` is the unique minimizer of `Q ↦ ⟪C, Q⟫_ℝ` on
`Matrix.transportPolytope a b`, every minimizer `Fdag` on `capTransportPolytope N M a b`
equals `Fstar`. -/
theorem eq_of_isMinOn_capTransportPolytope_of_unique {N : ℕ} {C M Fstar Fdag : Matrix ι κ ℝ}
    {a : ι → ℝ} {b : κ → ℝ} (hFstar : Fstar ∈ capTransportPolytope N M a b)
    (hmin : IsMinOn (fun Q ↦ ⟪C, Q⟫_ℝ) (transportPolytope a b) Fstar)
    (huniq : ∀ Q ∈ transportPolytope a b,
      IsMinOn (fun R ↦ ⟪C, R⟫_ℝ) (transportPolytope a b) Q → Q = Fstar)
    (hFdag : Fdag ∈ capTransportPolytope N M a b)
    (hmin_dag : IsMinOn (fun Q ↦ ⟪C, Q⟫_ℝ) (capTransportPolytope N M a b) Fdag) :
    Fdag = Fstar :=
  huniq Fdag hFdag.1 <| isMinOn_iff.2 fun R hR ↦
    (isMinOn_iff.1 hmin_dag Fstar hFstar).trans (isMinOn_iff.1 hmin R hR)

/-- Whenever `capTransportPolytope N M a b` is nonempty, there exists a plan
`F ∈ capTransportPolytope N M a b` minimizing `Q ↦ ⟪C, Q⟫_ℝ`. -/
theorem exists_isMinOn_capTransportPolytope {N : ℕ} (C : Matrix ι κ ℝ) {M : Matrix ι κ ℝ}
    {a : ι → ℝ} {b : κ → ℝ} (h : (capTransportPolytope N M a b).Nonempty) :
    ∃ F ∈ capTransportPolytope N M a b,
      IsMinOn (fun Q ↦ ⟪C, Q⟫_ℝ) (capTransportPolytope N M a b) F :=
  (isCompact_capTransportPolytope N M a b).exists_isMinOn h (continuous_inner_const C).continuousOn

/-- For fixed `N`, a minimizer of `Q ↦ ⟪C, Q⟫_ℝ` on `capTransportPolytope N M a b` exists
iff `capTransportPolytope N M a b` is nonempty. -/
theorem exists_isMinOn_capTransportPolytope_iff_nonempty (N : ℕ) (C M : Matrix ι κ ℝ)
    (a : ι → ℝ) (b : κ → ℝ) :
    (∃ F ∈ capTransportPolytope N M a b,
        IsMinOn (fun Q ↦ ⟪C, Q⟫_ℝ) (capTransportPolytope N M a b) F) ↔
      (capTransportPolytope N M a b).Nonempty :=
  ⟨fun ⟨F, hF, _⟩ ↦ ⟨F, hF⟩, exists_isMinOn_capTransportPolytope C⟩

/-- When `capTransportPolytope N M a b` is nonempty,
`capKantorovichValue N C M a b` is the least Frobenius cost on it. -/
theorem isLeast_image_capTransportPolytope {N : ℕ} (C : Matrix ι κ ℝ) {M : Matrix ι κ ℝ}
    {a : ι → ℝ} {b : κ → ℝ} (h : (capTransportPolytope N M a b).Nonempty) :
    IsLeast ((fun Q ↦ ⟪C, Q⟫_ℝ) '' capTransportPolytope N M a b)
      (capKantorovichValue N C M a b) := by
  obtain ⟨F, hF, hmin⟩ := exists_isMinOn_capTransportPolytope C h
  have hleast : IsLeast ((fun Q ↦ ⟪C, Q⟫_ℝ) '' capTransportPolytope N M a b) ⟪C, F⟫_ℝ :=
    ⟨⟨F, hF, rfl⟩, by rintro _ ⟨Q, hQ, rfl⟩; exact isMinOn_iff.1 hmin Q hQ⟩
  rwa [capKantorovichValue_def, hleast.csInf_eq]

/-- **Outer-product sufficient condition (scaled form).** For `0 < N`, probability weight vectors
`a` and `b`, and `(N : ℝ)⁻¹ * (a j * b k) ≤ M j k`,
`fun _ : Fin N ↦ (N : ℝ)⁻¹ • Matrix.vecMulVec a b` is feasible and
`Matrix.vecMulVec a b ∈ capTransportPolytope N M a b`. -/
theorem const_inv_smul_vecMulVec_mem_of_inv_mul_le {N : ℕ} (hN : 0 < N) {M : Matrix ι κ ℝ}
    {a : ι → ℝ} {b : κ → ℝ} (ha : MeasureTheory.IsWeightVec a)
    (hb : MeasureTheory.IsWeightVec b) (hM : ∀ j k, (N : ℝ)⁻¹ * (a j * b k) ≤ M j k) :
    (fun _ : Fin N ↦ (N : ℝ)⁻¹ • vecMulVec a b) ∈ timeCapPlanSet (fun _ : Fin N ↦ M) a b ∧
      vecMulVec a b ∈ capTransportPolytope N M a b := by
  have hNpos : 0 < (N : ℝ) := Nat.cast_pos.2 hN
  have hseq : (fun _ : Fin N ↦ (N : ℝ)⁻¹ • vecMulVec a b) ∈
      timeCapPlanSet (fun _ : Fin N ↦ M) a b := by
    rw [mem_timeCapPlanSet_iff_sum_mem_transportPolytope,
      sum_fin_inv_smul_matrix hN (vecMulVec a b)]
    refine ⟨fun _ j k ↦ ?_, vecMulVec_mem_transportPolytope ha hb⟩
    simp only [Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
    exact ⟨mul_nonneg (inv_nonneg.2 hNpos.le) (mul_nonneg (ha.nonneg j) (hb.nonneg k)), hM j k⟩
  refine ⟨hseq, ?_⟩
  rw [capTransportPolytope_eq_image_sum_timeCapPlanSet]
  exact ⟨_, hseq, sum_fin_inv_smul_matrix hN (vecMulVec a b)⟩

/-- **Outer-product sufficient condition (unscaled dominance form).** For `0 < N`, probability
weight vectors `a` and `b`, and `Matrix.vecMulVec a b j k ≤ M j k`, the fractioned outer-product
sequence is feasible and `capTransportPolytope N M a b` is nonempty. -/
theorem const_inv_smul_vecMulVec_mem_of_vecMulVec_le {N : ℕ} (hN : 0 < N) {M : Matrix ι κ ℝ}
    {a : ι → ℝ} {b : κ → ℝ} (ha : MeasureTheory.IsWeightVec a)
    (hb : MeasureTheory.IsWeightVec b) (hM : ∀ j k, vecMulVec a b j k ≤ M j k) :
    (fun _ : Fin N ↦ (N : ℝ)⁻¹ • vecMulVec a b) ∈ timeCapPlanSet (fun _ : Fin N ↦ M) a b ∧
      vecMulVec a b ∈ capTransportPolytope N M a b ∧
      (capTransportPolytope N M a b).Nonempty := by
  have hinv : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.2 hN)
  have hM' : ∀ j k, (N : ℝ)⁻¹ * (a j * b k) ≤ M j k := fun j k ↦
    (mul_le_mul_of_nonneg_right hinv (mul_nonneg (ha.nonneg j) (hb.nonneg k))).trans <| by
      simpa [vecMulVec_apply] using hM j k
  obtain ⟨hseq, hcap⟩ := const_inv_smul_vecMulVec_mem_of_inv_mul_le hN ha hb hM'
  exact ⟨hseq, hcap, ⟨vecMulVec a b, hcap⟩⟩

end RelaxationAndExistence

/-! ### 6. Uniform-in-time reformulation and ambient dimension reduction -/

section UniformReformulation

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Uniform-in-time capacity-constrained transport polytope `U_M^{Unif}(a, b)` over `N` steps. -/
def unifCapTransportPolytope (N : ℕ) (M : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) :
    Set (Matrix ι κ ℝ) :=
  {P | P ∈ transportPolytope a b ∧
    ∃ γhat : Matrix ι κ ℝ, P = (N : ℝ) • γhat ∧ ∀ j k, 0 ≤ γhat j k ∧ γhat j k ≤ M j k}

theorem unifCapTransportPolytope_def (N : ℕ) (M : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) :
    unifCapTransportPolytope N M a b = {P | P ∈ transportPolytope a b ∧
      ∃ γhat : Matrix ι κ ℝ, P = (N : ℝ) • γhat ∧ ∀ j k, 0 ≤ γhat j k ∧ γhat j k ≤ M j k} := rfl

@[simp, grind =]
theorem mem_unifCapTransportPolytope_iff {N : ℕ} {M P : Matrix ι κ ℝ} {a : ι → ℝ} {b : κ → ℝ} :
    P ∈ unifCapTransportPolytope N M a b ↔ P ∈ transportPolytope a b ∧
      ∃ γhat : Matrix ι κ ℝ, P = (N : ℝ) • γhat ∧ ∀ j k, 0 ≤ γhat j k ∧ γhat j k ≤ M j k := Iff.rfl

/-- `unifCapTransportPolytope N M a b ⊆ capTransportPolytope N M a b` for all `N`. -/
theorem unifCapTransportPolytope_subset_capTransportPolytope (N : ℕ) (M : Matrix ι κ ℝ)
    (a : ι → ℝ) (b : κ → ℝ) :
    unifCapTransportPolytope N M a b ⊆ capTransportPolytope N M a b := by
  rintro P ⟨hP, γhat, rfl, hbox⟩
  exact ⟨hP, fun _ ↦ γhat, (sum_fin_const_matrix N γhat).symm, fun _ j k ↦ hbox j k⟩

/-- **Time-averaging invariance lemma.** For `0 < N` and `0 ≤ γ i j k ≤ M j k`,
`γhat = (N : ℝ)⁻¹ • ∑ i, γ i` satisfies `0 ≤ γhat j k ≤ M j k`, `(N : ℝ) • γhat = ∑ i, γ i`, and
`∑ i, ⟪C, γ i⟫_ℝ = (N : ℝ) * ⟪C, γhat⟫_ℝ`. -/
theorem timeAverage_bounds_and_sum_and_inner {N : ℕ} (hN : 0 < N) (C M : Matrix ι κ ℝ)
    {γ : Fin N → Matrix ι κ ℝ} (hbox : ∀ i j k, 0 ≤ γ i j k ∧ γ i j k ≤ M j k) :
    (∀ j k, 0 ≤ ((N : ℝ)⁻¹ • ∑ i, γ i) j k ∧ ((N : ℝ)⁻¹ • ∑ i, γ i) j k ≤ M j k) ∧
      (N : ℝ) • ((N : ℝ)⁻¹ • ∑ i, γ i) = ∑ i, γ i ∧
      (∑ i, ⟪C, γ i⟫_ℝ) = (N : ℝ) * ⟪C, (N : ℝ)⁻¹ • ∑ i, γ i⟫_ℝ := by
  have hNpos : 0 < (N : ℝ) := Nat.cast_pos.2 hN
  have hsmul : (N : ℝ) • ((N : ℝ)⁻¹ • ∑ i, γ i) = ∑ i, γ i := smul_inv_smul₀ hNpos.ne' _
  refine ⟨fun j k ↦ ?_, hsmul, ?_⟩
  · simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    have hsum_le : ∑ i : Fin N, γ i j k ≤ (N : ℝ) * M j k :=
      (Finset.sum_le_sum fun i _ ↦ (hbox i j k).2).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul])
    exact ⟨mul_nonneg (inv_nonneg.2 hNpos.le) (Finset.sum_nonneg fun i _ ↦ (hbox i j k).1),
      (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.2 hNpos.le)).trans_eq
        (inv_mul_cancel_left₀ hNpos.ne' (M j k))⟩
  · rw [← inner_sum Finset.univ γ C, ← frobenius_real_inner_smul_right, hsmul]

/-- Replacing `γ ∈ timeCapPlanSet (fun _ : Fin N ↦ M) a b` (`0 < N`) by its constant time
average `fun _ : Fin N ↦ (N : ℝ)⁻¹ • ∑ i, γ i` preserves feasibility. -/
theorem const_timeAverage_mem_timeCapPlanSet {N : ℕ} (hN : 0 < N) {M : Matrix ι κ ℝ}
    {a : ι → ℝ} {b : κ → ℝ} {γ : Fin N → Matrix ι κ ℝ}
    (hγ : γ ∈ timeCapPlanSet (fun _ : Fin N ↦ M) a b) :
    (fun _ : Fin N ↦ (N : ℝ)⁻¹ • ∑ i, γ i) ∈ timeCapPlanSet (fun _ : Fin N ↦ M) a b := by
  obtain ⟨havg, _, _⟩ := timeAverage_bounds_and_sum_and_inner hN 0 M hγ.1
  rw [mem_timeCapPlanSet_iff, sum_fin_inv_smul_matrix hN (∑ i, γ i)]
  exact ⟨fun _ j k ↦ havg j k, hγ.2⟩

/-- Whenever `0 < N`, `unifCapTransportPolytope N M a b` equals
`capTransportPolytope N M a b`. -/
theorem unifCapTransportPolytope_eq_capTransportPolytope_of_pos {N : ℕ} (hN : 0 < N)
    (M : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) :
    unifCapTransportPolytope N M a b = capTransportPolytope N M a b := by
  refine Set.Subset.antisymm (unifCapTransportPolytope_subset_capTransportPolytope N M a b) ?_
  rintro F ⟨hF, γ, rfl, hbox⟩
  obtain ⟨havg, hsmul, _⟩ := timeAverage_bounds_and_sum_and_inner hN 0 M hbox
  exact ⟨hF, (N : ℝ)⁻¹ • ∑ i, γ i, hsmul.symm, havg⟩

/-- For all `N : ℕ`, if `0 ≤ M j k` for all `j` and `k`, then
`unifCapTransportPolytope N M a b = capTransportPolytope N M a b`. -/
theorem unifCapTransportPolytope_eq_capTransportPolytope_of_nonneg (N : ℕ) {M : Matrix ι κ ℝ}
    (hM : ∀ j k, 0 ≤ M j k) (a : ι → ℝ) (b : κ → ℝ) :
    unifCapTransportPolytope N M a b = capTransportPolytope N M a b := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine Set.Subset.antisymm (unifCapTransportPolytope_subset_capTransportPolytope 0 M a b) ?_
    rintro F ⟨hF, γ, rfl, _⟩; exact ⟨hF, 0, by simp, fun j k ↦ ⟨le_rfl, hM j k⟩⟩
  · exact unifCapTransportPolytope_eq_capTransportPolytope_of_pos hN M a b

/-- Whenever `0 < N`, the infimum of `⟪C, F⟫_ℝ` over `capTransportPolytope N M a b` equals
the infimum of `⟪C, P⟫_ℝ` over `unifCapTransportPolytope N M a b`. -/
theorem sInf_image_inner_capTransportPolytope_eq_unif_of_pos {N : ℕ} (hN : 0 < N)
    (C M : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) :
    sInf ((fun F ↦ ⟪C, F⟫_ℝ) '' capTransportPolytope N M a b) =
      sInf ((fun P ↦ ⟪C, P⟫_ℝ) '' unifCapTransportPolytope N M a b) := by
  rw [unifCapTransportPolytope_eq_capTransportPolytope_of_pos hN M a b]

/-- For all `N : ℕ` and entrywise nonnegative `M`, the infimum of `⟪C, F⟫_ℝ` over
`capTransportPolytope N M a b` equals the infimum over `unifCapTransportPolytope N M a b`. -/
theorem sInf_image_inner_capTransportPolytope_eq_unif_of_nonneg (N : ℕ) (C : Matrix ι κ ℝ)
    {M : Matrix ι κ ℝ} (hM : ∀ j k, 0 ≤ M j k) (a : ι → ℝ) (b : κ → ℝ) :
    sInf ((fun F ↦ ⟪C, F⟫_ℝ) '' capTransportPolytope N M a b) =
      sInf ((fun P ↦ ⟪C, P⟫_ℝ) '' unifCapTransportPolytope N M a b) := by
  rw [unifCapTransportPolytope_eq_capTransportPolytope_of_nonneg N hM a b]

/-- For `0 < N`, `(N : ℝ) • γhat ∈ unifCapTransportPolytope N M a b` iff
`0 ≤ γhat j k ≤ M j k` for all `j`, `k` and `((N : ℝ) • γhat).HasMarginals a b`. -/
theorem natCast_smul_mem_unifCapTransportPolytope_iff_of_pos {N : ℕ} (hN : 0 < N)
    (M γhat : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) :
    (N : ℝ) • γhat ∈ unifCapTransportPolytope N M a b ↔
      (∀ j k, 0 ≤ γhat j k ∧ γhat j k ≤ M j k) ∧ ((N : ℝ) • γhat).HasMarginals a b := by
  have hNpos : 0 < (N : ℝ) := Nat.cast_pos.2 hN
  rw [mem_unifCapTransportPolytope_iff, mem_transportPolytope]
  constructor
  · rintro ⟨⟨_, hmarg⟩, η, heq, hη⟩
    have hγeq : γhat = η := by simpa [inv_smul_smul₀ hNpos.ne'] using congrArg ((N : ℝ)⁻¹ • ·) heq
    rw [hγeq]; exact ⟨hη, hγeq ▸ hmarg⟩
  · rintro ⟨hbox, hmarg⟩
    refine ⟨⟨fun j k ↦ ?_, hmarg⟩, γhat, rfl, hbox⟩
    simp only [Matrix.smul_apply, smul_eq_mul]; exact mul_nonneg hNpos.le (hbox j k).1

/-- The real vector space `Fin N → Matrix ι κ ℝ` has dimension
`N * (Fintype.card ι * Fintype.card κ)`. -/
theorem finrank_fin_fun_matrix (N : ℕ) :
    Module.finrank ℝ (Fin N → Matrix ι κ ℝ) = N * (Fintype.card ι * Fintype.card κ) := by
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Module.finrank_matrix, Module.finrank_self, mul_one, smul_eq_mul]

/-- The real vector space `Matrix ι κ ℝ` has dimension `Fintype.card ι * Fintype.card κ`. -/
theorem finrank_matrix_real :
    Module.finrank ℝ (Matrix ι κ ℝ) = Fintype.card ι * Fintype.card κ := by
  rw [Module.finrank_matrix, Module.finrank_self, mul_one]

end UniformReformulation

end Papers.arxiv_2502_10607
