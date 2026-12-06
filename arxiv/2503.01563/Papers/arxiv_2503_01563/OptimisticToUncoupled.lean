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

public import Papers.arxiv_2503_01563.PolyhedralCover

import Papers.arxiv_2503_01563.CramerVertex

/-!
# Exact-Penalty Equivalence for Coupled Optimistic Linear Bilevel Optimization

Proves Theorem 3.4 (`opt-w-cc-to-opt-wo-cc.tex:12-38`, citing Corollary 2.3 in Henke, Lefebvre,
Schmidt, and Thürauf, *Optimization Letters* 19(3):689–697, 2025) from Section 3.2 of
`arXiv:2503.01563v3`: for every rational `CoupledOptimisticBilevel` instance `P` satisfying
standing assumptions (i)–(iii), admitting a bilevel-feasible leader decision
(`∃ x, P.toReal.IsFeasible x`), and satisfying uncoupled lower boundedness (`hunc_bdd`), there
exists `κ : ℚ` with `0 < κ` and `ratEntryBitSize κ ≤ 32 * P.bitSize ^ 3 + 12` such that
`P.toReal` and `(penalizedCoupledOptimistic P κ).toReal` share identical global optima and real /
extended-real optimal values, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2503_01563.exists_poly_penalty_coupledOptimistic_eq`.

## Source correspondence

Anchored to `opt-w-cc-to-opt-wo-cc.tex` (`arXiv:2503.01563v3`,
2026-05-07):
- Theorem 3.4 (`opt-w-cc-to-opt-wo-cc.tex:12-38`, citing Corollary 2.3 in Henke, Lefebvre,
  Schmidt, and Thürauf, *Optimization Letters* 19(3):689–697, 2025):
  `exists_poly_penalty_coupledOptimistic_eq`.

## Formalization notes

In `arXiv:2503.01563v3`, Standing Assumption (iii) (`P.SatisfiesStandingAssumptions`) bounds the
coupled objective from below on the bilevel feasible set `{x | P.toReal.IsFeasible x}`. The exact
penalty theorem additionally takes two explicit hypotheses: (1) existence of a bilevel-feasible
leader decision `∃ x, P.toReal.IsFeasible x` (as in Corollary 2.3 of Henke et al., 2025) and
(2) uncoupled lower boundedness `hunc_bdd : ∃ M : ℝ, ∀ x ∈ P.toReal.upperSet,`
`∀ y ∈ P.toReal.lowerArgmin x, M ≤ P.toReal.c ⬝ᵥ x + P.toReal.d ⬝ᵥ y`, ensuring that uncoupled
KKT polyhedral pieces are bounded below. See `Papers/arxiv_2503_01563/README.md`
(`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2503_01563

open scoped Matrix

section PolyPenalty

section Helpers

variable {ι_x ι_y μ_u μ_c μ_l : Type*}
  [Fintype ι_x] [Fintype ι_y] [Fintype μ_u] [Fintype μ_c] [Fintype μ_l]

private abbrev b₀Bound (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ) : ℕ :=
  2 ^ (2 * P.bitSize)
private abbrev d₁Bound (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ) : ℕ :=
  2 ^ (Fintype.card ι_y ^ 2) * (b₀Bound P) ^ Fintype.card ι_y
private abbrev bUBound (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ) : ℕ :=
  (Fintype.card μ_l + 1) * d₁Bound P * b₀Bound P
private abbrev rcDim (_P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ) : ℕ :=
  Fintype.card μ_u + Fintype.card μ_l + 1 + Fintype.card μ_c
private abbrev vxyDim (_P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ) : ℕ :=
  Fintype.card ι_x + Fintype.card ι_y
private abbrev cVertBound (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ) : ℕ :=
  2 ^ (rcDim P ^ 2) * (bUBound P) ^ rcDim P
private abbrev uBound (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ) : ℕ :=
  vxyDim P * bUBound P * cVertBound P
private abbrev wGlobalBound (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ) : ℕ :=
  2 ^ (vxyDim P ^ 2) * (bUBound P) ^ vxyDim P
private abbrev qGapBound (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ) : ℕ :=
  2 ^ ((rcDim P + 1) ^ 2) * (bUBound P) ^ (rcDim P + 1)
private abbrev kappaNat (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ) : ℕ :=
  Fintype.card μ_c * commonDenom P * max (d₁Bound P) (wGlobalBound P) +
    (2 * uBound P + 1) * qGapBound P + 1

private lemma d₁Bound_pos (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ) : 1 ≤ d₁Bound P :=
  Nat.mul_pos Nat.one_le_two_pow (Nat.pow_pos Nat.one_le_two_pow)
private lemma bUBound_pos (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ) : 1 ≤ bUBound P :=
  Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (d₁Bound_pos P)) Nat.one_le_two_pow
private lemma b₀Bound_le_bUBound (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ) :
    b₀Bound P ≤ bUBound P :=
  Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos _) (d₁Bound_pos P))

omit [Fintype μ_u] [Fintype μ_c] [Fintype μ_l] in
private lemma coupled_bddBelow_feasible (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ)
    (hP : P.SatisfiesStandingAssumptions) :
    BddBelow (P.toReal.objective '' {x | P.toReal.IsFeasible x}) :=
  hP.bddBelow_objective

private lemma exists_kkt_piece_of_mem_lowerArgmin
    (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ)
    (hP : P.SatisfiesStandingAssumptions) {x : ι_x → ℝ} {y : ι_y → ℝ}
    (hx : x ∈ P.toReal.upperSet) (hy : y ∈ P.toReal.lowerArgmin x) :
    ∃ (q_u : ℕ) (p_u : μ_l → ℤ),
      1 ≤ q_u ∧ q_u ≤ d₁Bound P ∧ (∀ l, (p_u l).natAbs ≤ d₁Bound P) ∧
      ((fun r ↦ (polyRhs (scaleBilevelToInt P) p_u r : ℝ)) ≤
        (polyMat (scaleBilevelToInt P) q_u p_u).map (Int.cast : ℤ → ℝ) *ᵥ Sum.elim x y) ∧
      ∀ (x' : ι_x → ℝ) (y' : ι_y → ℝ),
        ((fun r ↦ (polyRhs (scaleBilevelToInt P) p_u r : ℝ)) ≤
          (polyMat (scaleBilevelToInt P) q_u p_u).map (Int.cast : ℤ → ℝ) *ᵥ Sum.elim x' y') →
        x' ∈ P.toReal.upperSet ∧ y' ∈ P.toReal.lowerArgmin x' := by
  classical
  let PZ := scaleBilevelToInt P
  let Q₀ : ℝ := (commonDenom P : ℝ)
  have hQ₀_R_pos : (0 : ℝ) < Q₀ := Nat.cast_pos.mpr (commonDenom_pos P)
  obtain ⟨_, _, _, _, hfZ_b, _, _, _, _, hDZ_b, _⟩ := scaleBilevelToInt_entry_bound P
  obtain ⟨_, _, _, _, _, _, _, _, hCZ_c, _, hbZ_c⟩ := scaleBilevelToInt_cast_eq P
  have hLF := hP.lowerFeasible_nonempty_isCompact hx
  have hcont_f : Continuous fun w : ι_y → ℝ ↦ P.toReal.f ⬝ᵥ w := by
    let ℓ : (ι_y → ℝ) →L[ℝ] ℝ := ∑ j : ι_y, P.toReal.f j • ContinuousLinearMap.proj j
    have hℓ : (fun w : ι_y → ℝ ↦ P.toReal.f ⬝ᵥ w) = ℓ := by ext w; simp [ℓ, dotProduct]
    exact hℓ ▸ ℓ.continuous
  obtain ⟨M_l, hMl⟩ := (hLF.2.image hcont_f).bddBelow
  obtain ⟨y₁, u₁, hy₁_feas, _, hu₁_basic, hstrong₁⟩ :=
    exists_basic_dual_certificate_of_ineq_bddBelow (M := PZ.D.map (Int.cast : ℤ → ℝ))
      (r := fun l ↦ (PZ.b l : ℝ) - (PZ.C.map (Int.cast : ℤ → ℝ) *ᵥ x) l)
      (c := fun j ↦ (PZ.f j : ℝ)) (δ := Q₀ * M_l)
      (by
        obtain ⟨w₀, hw₀⟩ := hLF.1; refine ⟨w₀, fun l ↦ ?_⟩
        have hl := (lowerFeasible_scaled_iff P x w₀).mp hw₀ l
        simp only [Pi.add_apply, Matrix.mulVec, dotProduct] at hl ⊢; linarith)
      (fun w hw ↦ by
        have hw' : w ∈ P.toReal.lowerFeasible x := (lowerFeasible_scaled_iff P x w).mpr fun l ↦ by
          have hl := hw l; simp only [Pi.add_apply, Matrix.mulVec, dotProduct] at hl ⊢; linarith
        rw [scaled_dot_f]; exact mul_le_mul_of_nonneg_left (hMl ⟨w, hw', rfl⟩) hQ₀_R_pos.le)
  obtain ⟨q_u, p_u, _, hq1, hqD, hp, hu_eq, -, -⟩ :=
    exists_int_ratio_of_isBasicFeasible_int Nat.one_le_two_pow (fun j l ↦ hDZ_b l j) hfZ_b
      hu₁_basic
  have hr_dot (x' : ι_x → ℝ) :
      (fun l ↦ (PZ.b l : ℝ) - (PZ.C.map (Int.cast : ℤ → ℝ) *ᵥ x') l) ⬝ᵥ u₁ =
        Q₀ * ((P.toReal.b - P.toReal.C *ᵥ x') ⬝ᵥ u₁) := by
    simp only [dotProduct, Pi.sub_apply, Matrix.mulVec, Matrix.map_apply, sub_mul,
      Finset.sum_sub_distrib, mul_sub]
    congr 1
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hbl : (PZ.b l : ℝ) = Q₀ * P.toReal.b l := congrFun hbZ_c l; rw [hbl]; ring
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hCl : ∑ i : ι_x, (PZ.C l i : ℝ) * x' i = Q₀ * ∑ i : ι_x, P.toReal.C l i * x' i := by
        have hrow (i) : (PZ.C l i : ℝ) = Q₀ * P.toReal.C l i := congrFun (congrFun hCZ_c l) i
        simp only [Finset.mul_sum, hrow, mul_assoc]
      rw [hCl]; ring
  have hcov : P.toReal.f ⬝ᵥ y ≤ (P.toReal.b - P.toReal.C *ᵥ x) ⬝ᵥ u₁ := by
    have hy₁_lfeas : y₁ ∈ P.toReal.lowerFeasible x :=
      (lowerFeasible_scaled_iff P x y₁).mpr fun l ↦ by
        have hl := hy₁_feas l; simp only [Pi.add_apply, Matrix.mulVec, dotProduct] at hl ⊢; linarith
    have hfy : (fun j ↦ (PZ.f j : ℝ)) ⬝ᵥ y ≤ (fun j ↦ (PZ.f j : ℝ)) ⬝ᵥ y₁ := by
      rw [scaled_dot_f, scaled_dot_f]
      exact mul_le_mul_of_nonneg_left (hy.2 y₁ hy₁_lfeas) hQ₀_R_pos.le
    rw [scaled_dot_f] at hfy
    linarith [le_of_mul_le_mul_left (hfy.trans (hstrong₁.symm.trans (hr_dot x)).le) hQ₀_R_pos]
  refine ⟨q_u, p_u, hq1, hqD, fun l ↦ (hp l).2,
    (poly_mem_iff P hq1 hu_eq x y).mpr ⟨hx, hy.1, hcov⟩, fun x' y' hz' ↦ ?_⟩
  obtain ⟨hx', hy'F, hle'⟩ := (poly_mem_iff P hq1 hu_eq x' y').mp hz'
  refine ⟨hx', hy'F, fun y'' hy'' ↦ hle'.trans ?_⟩
  have hweak : (fun l ↦ (PZ.b l : ℝ) - (PZ.C.map (Int.cast : ℤ → ℝ) *ᵥ x') l) ⬝ᵥ u₁ ≤
      (fun j ↦ (PZ.f j : ℝ)) ⬝ᵥ y'' := by
    have hl := (lowerFeasible_scaled_iff P x' y'').mp hy''
    calc _ ≤ (PZ.D.map (Int.cast : ℤ → ℝ) *ᵥ y'') ⬝ᵥ u₁ := Finset.sum_le_sum fun l _ ↦
          mul_le_mul_of_nonneg_right (by
            have := hl l; simp only [Pi.add_apply, Matrix.mulVec, dotProduct] at this ⊢; linarith)
            (hu₁_basic.isPrimalFeasible.nonneg l)
      _ = (fun j ↦ (PZ.f j : ℝ)) ⬝ᵥ y'' := by
          rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
            hu₁_basic.isPrimalFeasible.mulVec_eq]
  rw [hr_dot x', scaled_dot_f] at hweak; exact le_of_mul_le_mul_left hweak hQ₀_R_pos

private lemma augPoly_sound {P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ}
    {q₀ : ℕ} {p₀ : μ_l → ℤ}
    (hsound : ∀ (x' : ι_x → ℝ) (y' : ι_y → ℝ), ((fun r ↦ (polyRhs (scaleBilevelToInt P) p₀ r : ℝ)) ≤
      (polyMat (scaleBilevelToInt P) q₀ p₀).map (Int.cast : ℤ → ℝ) *ᵥ Sum.elim x' y') →
      x' ∈ P.toReal.upperSet ∧ y' ∈ P.toReal.lowerArgmin x') {z : ι_x ⊕ ι_y → ℝ}
    (hz : (fun r ↦ (augPolyRhs (scaleBilevelToInt P) p₀ r : ℝ)) ≤
      (augPolyMat (scaleBilevelToInt P) q₀ p₀).map (Int.cast : ℤ → ℝ) *ᵥ z) :
    (fun j ↦ z (.inl j)) ∈ P.toReal.upperSet ∧
      (fun k ↦ z (.inr k)) ∈ P.toReal.coupledLowerArgmin (fun j ↦ z (.inl j)) := by
  obtain ⟨hx, hyS⟩ := hsound (fun j ↦ z (.inl j)) (fun k ↦ z (.inr k)) (fun r ↦ by
    have hr := hz (.inl r); rw [augPolyRhs_def, augPolyMat_def] at hr
    simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using hr)
  refine ⟨hx, hyS, (coupling_scaled_iff P _ _).mpr fun i ↦ ?_⟩
  have hi := hz (.inr i); rw [augPolyRhs_def, augPolyMat_def] at hi
  simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using hi

private lemma augPoly_row_inl {P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ}
    {q₀ : ℕ} {p₀ : μ_l → ℤ} {x : ι_x → ℝ} {y : ι_y → ℝ}
    (hpm : (fun r ↦ (polyRhs (scaleBilevelToInt P) p₀ r : ℝ)) ≤
      (polyMat (scaleBilevelToInt P) q₀ p₀).map (Int.cast : ℤ → ℝ) *ᵥ Sum.elim x y)
    (r : (μ_u ⊕ μ_l) ⊕ Unit) :
    (augPolyRhs (scaleBilevelToInt P) p₀ (.inl r) : ℝ) ≤
      ((augPolyMat (scaleBilevelToInt P) q₀ p₀).map
        (Int.cast : ℤ → ℝ) *ᵥ Sum.elim x y) (.inl r) := by
  rw [augPolyRhs_def, augPolyMat_def]
  simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using hpm r

private lemma augPoly_row_inr_eq {P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ}
    {q₀ : ℕ} {p₀ : μ_l → ℤ} {x : ι_x → ℝ} {y : ι_y → ℝ} (i : μ_c) :
    (augPolyRhs (scaleBilevelToInt P) p₀ (.inr i) : ℝ) = ((scaleBilevelToInt P).a i : ℝ) ∧
    ((augPolyMat (scaleBilevelToInt P) q₀ p₀).map (Int.cast : ℤ → ℝ) *ᵥ Sum.elim x y) (.inr i) =
      ((scaleBilevelToInt P).A.map (Int.cast : ℤ → ℝ) *ᵥ x) i +
        ((scaleBilevelToInt P).B.map (Int.cast : ℤ → ℝ) *ᵥ y) i := by
  rw [augPolyRhs_def, augPolyMat_def]; simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private lemma penalized_objective_eq_of_isFeasible
    (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ)
    (hP : P.SatisfiesStandingAssumptions) {κ_R : ℝ} {x : ι_x → ℝ}
    (hκ_ge : (Fintype.card μ_c : ℝ) * (commonDenom P : ℝ) * (d₁Bound P : ℝ) ≤ κ_R)
    (hxf : P.toReal.IsFeasible x) :
    (penalizedCoupledOptimistic P.toReal κ_R).objective x = P.toReal.objective x := by
  classical
  let PZ := scaleBilevelToInt P
  let Q₀ : ℕ := commonDenom P
  have hQ₀_pos : 0 < Q₀ := commonDenom_pos P
  have hQ₀_R_pos : (0 : ℝ) < (Q₀ : ℝ) := Nat.cast_pos.mpr hQ₀_pos
  obtain ⟨_, _, _, hdZ_b, hfZ_b, _, hBZ_b, _, _, hDZ_b, _⟩ := scaleBilevelToInt_entry_bound P
  obtain ⟨_, _, _, _, _, hAZ_c, hBZ_c, haZ_c, _, _, _⟩ := scaleBilevelToInt_cast_eq P
  have hκ_pos : 0 ≤ κ_R := le_trans
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) hκ_ge
  have hLF := hP.lowerFeasible_nonempty_isCompact hxf.1
  obtain ⟨hpen_feas, y_pen, hy_pen_S, hpen_obj⟩ :=
    penalizedCoupledOptimistic_isFeasible_of_isCompact hκ_pos hxf.1 hLF.1 hLF.2
  refine le_antisymm (penalizedCoupledOptimistic_objective_le_of_isFeasible hxf hpen_feas) ?_
  obtain ⟨_, y_opt, hy_opt_C, hP_obj, hP_min⟩ :=
    P.toReal.isFeasible_and_exists_attains_of_isCompact hxf.1 hLF.1 hLF.2 hxf.2.1
  rw [hpen_obj, hP_obj]
  let M_inner_Z : Matrix ((μ_l ⊕ Unit) ⊕ μ_c) ι_y ℤ :=
    Matrix.of (Sum.elim (Sum.elim PZ.D (fun _ j ↦ -PZ.f j)) PZ.B)
  have hM1 (l j) : (M_inner_Z (.inl (.inl l)) j : ℝ) = (PZ.D l j : ℝ) := rfl
  have hM2 (j) : (M_inner_Z (.inl (.inr ())) j : ℝ) = -(PZ.f j : ℝ) := Int.cast_neg (PZ.f j)
  have hM3 (i j) : (M_inner_Z (.inr i) j : ℝ) = (PZ.B i j : ℝ) := rfl
  have hM_inner_b : ∀ r j, (M_inner_Z r j).natAbs ≤ b₀Bound P := fun r j ↦ match r with
    | .inl (.inl l) => hDZ_b l j | .inl (.inr _) => (Int.natAbs_neg _).trans_le (hfZ_b j)
    | .inr i => hBZ_b i j
  let φ_Z : ℝ := (fun j ↦ (PZ.f j : ℝ)) ⬝ᵥ y_opt
  let r_inner : (μ_l ⊕ Unit) ⊕ μ_c → ℝ :=
    Sum.elim (Sum.elim (fun l ↦ (PZ.b l : ℝ) - (PZ.C.map (Int.cast : ℤ → ℝ) *ᵥ x) l)
      (fun _ ↦ -φ_Z)) (fun i ↦ (PZ.a i : ℝ) - (PZ.A.map (Int.cast : ℤ → ℝ) *ᵥ x) i)
  have h_inner_feas_iff (y : ι_y → ℝ) :
      r_inner ≤ M_inner_Z.map (Int.cast : ℤ → ℝ) *ᵥ y ↔ y ∈ P.toReal.coupledLowerArgmin x := by
    rw [P.toReal.mem_coupledLowerArgmin_iff, P.toReal.mem_lowerArgmin_iff,
      lowerFeasible_scaled_iff, coupling_scaled_iff]
    simp only [Pi.le_def, Pi.add_apply, Sum.forall, r_inner, Matrix.mulVec, dotProduct,
      Matrix.map_apply, Sum.elim_inl, Sum.elim_inr, hM1, hM2, hM3]
    refine ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨fun l ↦ by have := h1 l; linarith, fun y' hy' ↦ ?_⟩,
      fun i ↦ by have := h3 i; linarith⟩, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨fun l ↦ by have := h1 l; linarith,
      ?_⟩, fun i ↦ by have := h3 i; linarith⟩⟩
    · have hy'_f : (fun j ↦ (PZ.f j : ℝ)) ⬝ᵥ y_opt ≤ (fun j ↦ (PZ.f j : ℝ)) ⬝ᵥ y' := by
        rw [scaled_dot_f, scaled_dot_f]
        exact mul_le_mul_of_nonneg_left (hy_opt_C.1.2 y' hy') hQ₀_R_pos.le
      have hfy_le : (fun j ↦ (PZ.f j : ℝ)) ⬝ᵥ y ≤ (fun j ↦ (PZ.f j : ℝ)) ⬝ᵥ y' := by
        have := h2 (); dsimp [φ_Z] at this
        simp only [dotProduct, neg_mul, Finset.sum_neg_distrib] at this hy'_f ⊢; linarith
      rw [scaled_dot_f, scaled_dot_f] at hfy_le; exact le_of_mul_le_mul_left hfy_le hQ₀_R_pos
    · intro _; dsimp [φ_Z]
      have hmul : (commonDenom P : ℝ) * (P.toReal.f ⬝ᵥ y) ≤
          (commonDenom P : ℝ) * (P.toReal.f ⬝ᵥ y_opt) :=
        mul_le_mul_of_nonneg_left (h2 y_opt hy_opt_C.1.1) hQ₀_R_pos.le
      rw [← scaled_dot_f, ← scaled_dot_f] at hmul
      simp only [dotProduct, neg_mul, Finset.sum_neg_distrib] at *; linarith
  obtain ⟨z_star, u_star, hz_star_feas, hz_star_min, hu_star_eq, hu_star_bnd, hstrong⟩ :=
    exists_poly_int_dual_bound_of_ineq_real_rhs (r := r_inner)
      (δ := (fun j ↦ (PZ.d j : ℝ)) ⬝ᵥ y_opt)
      (B := b₀Bound P) Nat.one_le_two_pow hM_inner_b hdZ_b
      ⟨y_opt, (h_inner_feas_iff y_opt).mpr hy_opt_C⟩
      (fun y hy ↦ by
        rw [scaled_dot_d, scaled_dot_d]
        exact mul_le_mul_of_nonneg_left (hP_min y ((h_inner_feas_iff y).mp hy)) hQ₀_R_pos.le)
  have hz_star_eq : (fun j ↦ (PZ.d j : ℝ)) ⬝ᵥ z_star = (fun j ↦ (PZ.d j : ℝ)) ⬝ᵥ y_opt := by
    refine le_antisymm (hz_star_min y_opt ((h_inner_feas_iff y_opt).mpr hy_opt_C)) ?_
    rw [scaled_dot_d, scaled_dot_d]
    exact mul_le_mul_of_nonneg_left
      (hP_min z_star ((h_inner_feas_iff z_star).mp hz_star_feas)) hQ₀_R_pos.le
  have hweak := weak_duality_slack_bound (fun k ↦ (hu_star_bnd k).1) hu_star_eq hstrong
    (z := y_pen) (ε := couplingViolation P.toReal x y_pen) (Q₀ := (Q₀ : ℝ)) (κ_R := κ_R)
    (fun r ↦ by
      rcases r with l | _
      · have hl := (lowerFeasible_scaled_iff P x y_pen).mp hy_pen_S.1 l
        change ((PZ.b l : ℝ) - (PZ.C.map (Int.cast : ℤ → ℝ) *ᵥ x) l) ≤
          (PZ.D.map (Int.cast : ℤ → ℝ) *ᵥ y_pen) l
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.add_apply] at hl ⊢
        dsimp [PZ] at *; linarith
      · have hfmul := mul_le_mul_of_nonneg_left (hy_pen_S.2 y_opt hy_opt_C.1.1) hQ₀_R_pos.le
        rw [← scaled_dot_f, ← scaled_dot_f] at hfmul
        change -φ_Z ≤ ∑ j : ι_y, ((-PZ.f j : ℤ) : ℝ) * y_pen j
        dsimp [φ_Z, PZ] at *
        simp only [dotProduct, Int.cast_neg, neg_mul, Finset.sum_neg_distrib] at *; linarith)
    (fun i ↦ by
      have hvmul := mul_le_mul_of_nonneg_left (le_couplingViolation P.toReal x y_pen i) hQ₀_R_pos.le
      have hai : (PZ.a i : ℝ) = (Q₀ : ℝ) * P.toReal.a i := congrFun haZ_c i
      have hAi : (PZ.A.map (Int.cast : ℤ → ℝ) *ᵥ x) i = (Q₀ : ℝ) * (P.toReal.A *ᵥ x) i := by
        have hrow (j) : (PZ.A i j : ℝ) = (Q₀ : ℝ) * P.toReal.A i j := congrFun (congrFun hAZ_c i) j
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.mul_sum, hrow, mul_assoc]
      have hBi : (PZ.B.map (Int.cast : ℤ → ℝ) *ᵥ y_pen) i =
          (Q₀ : ℝ) * (P.toReal.B *ᵥ y_pen) i := by
        have hrow (j) : (PZ.B i j : ℝ) = (Q₀ : ℝ) * P.toReal.B i j := congrFun (congrFun hBZ_c i) j
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.mul_sum, hrow, mul_assoc]
      change ((PZ.a i : ℝ) - (PZ.A.map (Int.cast : ℤ → ℝ) *ᵥ x) i) ≤
        (PZ.B.map (Int.cast : ℤ → ℝ) *ᵥ y_pen) i + (Q₀ : ℝ) * couplingViolation P.toReal x y_pen
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, mul_sub] at hvmul hAi hBi ⊢
      dsimp [PZ] at *; linarith)
    (couplingViolation_nonneg P.toReal x y_pen)
    (calc ∑ i : μ_c, (Q₀ : ℝ) * u_star (.inr i)
        ≤ ∑ _ : μ_c, (Q₀ : ℝ) * (d₁Bound P : ℝ) := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (hu_star_bnd (.inr i)).2 (Nat.cast_nonneg Q₀)
      _ = (Fintype.card μ_c : ℝ) * (Q₀ : ℝ) * (d₁Bound P : ℝ) := by simp [mul_assoc]
      _ ≤ κ_R := hκ_ge)
  rw [hz_star_eq, scaled_dot_d, scaled_dot_d] at hweak
  have hQ_viol := le_mul_of_one_le_left
    (mul_nonneg hκ_pos (couplingViolation_nonneg P.toReal x y_pen))
    (show (1 : ℝ) ≤ (Q₀ : ℝ) by exact_mod_cast hQ₀_pos)
  have hweak' : (Q₀ : ℝ) * (P.toReal.d ⬝ᵥ y_opt) ≤
      (Q₀ : ℝ) * (P.toReal.d ⬝ᵥ y_pen + κ_R * couplingViolation P.toReal x y_pen) := by
    linarith [mul_add (Q₀ : ℝ) (P.toReal.d ⬝ᵥ y_pen) (κ_R * couplingViolation P.toReal x y_pen)]
  linarith [le_of_mul_le_mul_left hweak' hQ₀_R_pos]

private lemma optValue_le_cramer_bound (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ)
    (hP : P.SatisfiesStandingAssumptions) (hfeas : ∃ x, P.toReal.IsFeasible x)
    (hunc_bdd : ∃ M : ℝ, ∀ x ∈ P.toReal.upperSet, ∀ y ∈ P.toReal.lowerArgmin x,
      M ≤ P.toReal.c ⬝ᵥ x + P.toReal.d ⬝ᵥ y) :
    P.toReal.optValue ≤ (uBound P : ℝ) := by
  classical
  let PZ := scaleBilevelToInt P
  let Q₀ : ℕ := commonDenom P
  have hQ₀_pos : 0 < Q₀ := commonDenom_pos P
  have hQ₀_R_pos : (0 : ℝ) < (Q₀ : ℝ) := Nat.cast_pos.mpr hQ₀_pos
  obtain ⟨M_stand, hM_stand⟩ := hunc_bdd; obtain ⟨x₀, hx₀⟩ := hfeas
  have hLF₀ := hP.lowerFeasible_nonempty_isCompact hx₀.1
  obtain ⟨_, y₀, hy₀, _, _⟩ :=
    P.toReal.isFeasible_and_exists_attains_of_isCompact hx₀.1 hLF₀.1 hLF₀.2 hx₀.2.1
  obtain ⟨q₀, p₀, _, hq₀D, hp₀, hpm₀, hsound₀⟩ :=
    exists_kkt_piece_of_mem_lowerArgmin P hP hx₀.1 hy₀.1
  obtain ⟨haug_M, haug_r⟩ := augPolyMat_rhs_entry_bound P hq₀D hp₀
  obtain ⟨z_v, q_v, p_v, hz_v_feas, _, hq_v1, _, hp_vB, hz_v_eq⟩ :=
    exists_int_ratio_primal_optimal_of_ineq_bddBelow_int (M_Z := augPolyMat PZ q₀ p₀)
      (r_Z := augPolyRhs PZ p₀) (c := fun w ↦ (cdVec P w : ℝ)) (δ := (Q₀ : ℝ) * M_stand)
      (bUBound_pos P) haug_M haug_r ⟨Sum.elim x₀ y₀, fun r ↦ by
        rcases r with r | i
        · exact augPoly_row_inl hpm₀ r
        · have hi := (coupling_scaled_iff P x₀ y₀).mp hy₀.2 i
          have hrow := augPoly_row_inr_eq (P := P) (q₀ := q₀) (p₀ := p₀) (x := x₀) (y := y₀) i
          dsimp only; rw [hrow.1, hrow.2]; exact hi⟩ (fun z hz ↦ by
        obtain ⟨hx, hyC⟩ := augPoly_sound hsound₀ hz; rw [cdVec_dotProduct]
        exact mul_le_mul_of_nonneg_left (hM_stand _ hx _ hyC.1) hQ₀_R_pos.le)
  obtain ⟨hx_v, hy_vC⟩ := augPoly_sound hsound₀ hz_v_feas
  have hLF_v := hP.lowerFeasible_nonempty_isCompact hx_v
  obtain ⟨hx_v_feas, _, _, _, _⟩ :=
    P.toReal.isFeasible_and_exists_attains_of_isCompact hx_v hLF_v.1 hLF_v.2 ⟨_, hy_vC⟩
  have hopt_le_v : P.toReal.optValue ≤
      P.toReal.c ⬝ᵥ (fun j ↦ z_v (.inl j)) + P.toReal.d ⬝ᵥ (fun k ↦ z_v (.inr k)) :=
    (csInf_le (coupled_bddBelow_feasible P hP) ⟨_, hx_v_feas, rfl⟩).trans
      (P.toReal.objective_le_of_mem_coupledLowerArgmin hx_v_feas hy_vC)
  have hcard_rc : Fintype.card (((μ_u ⊕ μ_l) ⊕ Unit) ⊕ μ_c) = rcDim P := by simp [rcDim]
  have hlin := cramer_linear_obj_le hq_v1 (cdVec_natAbs_le P)
    (fun w ↦ by have := hp_vB w; rwa [hcard_rc] at this) hz_v_eq
  have hcd_le : (fun w ↦ (cdVec P w : ℝ)) ⬝ᵥ z_v ≤ (Q₀ : ℝ) * (uBound P : ℝ) := by
    have hlin' : |(fun w ↦ (cdVec P w : ℝ)) ⬝ᵥ z_v| ≤ (uBound P : ℝ) := by
      simpa [uBound, vxyDim, cVertBound] using hlin
    exact ((le_abs_self _).trans hlin').trans (le_mul_of_one_le_left
      (Nat.cast_nonneg _) (show (1 : ℝ) ≤ (Q₀ : ℝ) by exact_mod_cast hQ₀_pos))
  rw [cdVec_dotProduct] at hcd_le; exact hopt_le_v.trans (le_of_mul_le_mul_left hcd_le hQ₀_R_pos)

private lemma neg_cramer_bound_le_objective_of_mem_lowerArgmin
    (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ)
    (hP : P.SatisfiesStandingAssumptions)
    (hunc_bdd : ∃ M : ℝ, ∀ x ∈ P.toReal.upperSet, ∀ y ∈ P.toReal.lowerArgmin x,
      M ≤ P.toReal.c ⬝ᵥ x + P.toReal.d ⬝ᵥ y)
    {x : ι_x → ℝ} {y : ι_y → ℝ}
    (hx : x ∈ P.toReal.upperSet) (hy : y ∈ P.toReal.lowerArgmin x) :
    -(uBound P : ℝ) ≤ P.toReal.c ⬝ᵥ x + P.toReal.d ⬝ᵥ y := by
  classical
  let PZ := scaleBilevelToInt P
  let Q₀ : ℕ := commonDenom P
  have hQ₀_pos : 0 < Q₀ := commonDenom_pos P
  have hQ₀_R_pos : (0 : ℝ) < (Q₀ : ℝ) := Nat.cast_pos.mpr hQ₀_pos
  obtain ⟨M_stand, hM_stand⟩ := hunc_bdd
  obtain ⟨q_u, p_u, _, hqD, hp, hpm, hsound⟩ :=
    exists_kkt_piece_of_mem_lowerArgmin P hP hx hy
  obtain ⟨hM_b, hr_b⟩ := polyMat_rhs_entry_bound P hqD hp
  have hcard_p : Fintype.card ((μ_u ⊕ μ_l) ⊕ Unit) ≤ rcDim P := by simp [rcDim]
  obtain ⟨z_m, q_m, p_m, _, hz_m_min, hq_m1, _, hp_mB, hz_m_eq⟩ :=
    exists_int_ratio_primal_optimal_of_ineq_bddBelow_int (M_Z := polyMat PZ q_u p_u)
      (r_Z := polyRhs PZ p_u) (c := fun w ↦ (cdVec P w : ℝ)) (δ := (Q₀ : ℝ) * M_stand)
      (bUBound_pos P) hM_b hr_b ⟨Sum.elim x y, hpm⟩
      (fun z hz ↦ by
        obtain ⟨hx', hyS'⟩ := hsound (fun j ↦ z (.inl j)) (fun k ↦ z (.inr k))
          (by convert hz; ext (_ | _) <;> rfl)
        rw [cdVec_dotProduct]
        exact mul_le_mul_of_nonneg_left (hM_stand _ hx' _ hyS') hQ₀_R_pos.le)
  have hmin_le := hz_m_min (Sum.elim x y) hpm
  have hlin := cramer_linear_obj_le hq_m1 (cdVec_natAbs_le P)
    (fun w ↦ (hp_mB w).trans (Nat.mul_le_mul (Nat.pow_le_pow_right Nat.zero_lt_two
      (Nat.pow_le_pow_left hcard_p 2)) (Nat.pow_le_pow_right (bUBound_pos P) hcard_p))) hz_m_eq
  have hcd_ge : (Q₀ : ℝ) * (-(uBound P : ℝ)) ≤ (fun w ↦ (cdVec P w : ℝ)) ⬝ᵥ z_m := by
    have h1 : -(uBound P : ℝ) ≤ (fun w ↦ (cdVec P w : ℝ)) ⬝ᵥ z_m := by
      simpa [uBound, vxyDim, cVertBound] using (abs_le.mp hlin).1
    nlinarith [show (1 : ℝ) ≤ (Q₀ : ℝ) by exact_mod_cast hQ₀_pos,
      (Nat.cast_nonneg _ : (0 : ℝ) ≤ uBound P)]
  have hsum_cd : (fun w ↦ (cdVec P w : ℝ)) ⬝ᵥ Sum.elim x y =
      (Q₀ : ℝ) * (P.toReal.c ⬝ᵥ x + P.toReal.d ⬝ᵥ y) := by
    simpa using cdVec_dotProduct P (Sum.elim x y)
  rw [hsum_cd] at hmin_le; exact le_of_mul_le_mul_left (hcd_ge.trans hmin_le) hQ₀_R_pos

private lemma optValue_lt_penalized_objective_of_not_isFeasible
    (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ)
    (hP : P.SatisfiesStandingAssumptions) (hfeas : ∃ x, P.toReal.IsFeasible x)
    (hunc_bdd : ∃ M : ℝ, ∀ x ∈ P.toReal.upperSet, ∀ y ∈ P.toReal.lowerArgmin x,
      M ≤ P.toReal.c ⬝ᵥ x + P.toReal.d ⬝ᵥ y)
    {κ_nat : ℕ} {x : ι_x → ℝ}
    (hx : x ∈ P.toReal.upperSet) (hnot : ¬ P.toReal.IsFeasible x)
    (hκ_W : Fintype.card μ_c * commonDenom P * wGlobalBound P ≤ κ_nat - 1)
    (hκ_gap : (2 * uBound P + 1) * qGapBound P ≤ κ_nat) :
    P.toReal.optValue < (penalizedCoupledOptimistic P.toReal (κ_nat : ℝ)).objective x := by
  classical
  let PZ := scaleBilevelToInt P
  let Q₀ : ℕ := commonDenom P
  have hQ₀_pos : 0 < Q₀ := commonDenom_pos P
  have hQ₀_R_pos : (0 : ℝ) < (Q₀ : ℝ) := Nat.cast_pos.mpr hQ₀_pos
  have hQ_gap_pos : 0 < qGapBound P :=
    Nat.mul_pos Nat.one_le_two_pow (Nat.pow_pos (bUBound_pos P))
  obtain ⟨_, _, _, _, _, hAZ_c, hBZ_c, haZ_c, _, _, _⟩ := scaleBilevelToInt_cast_eq P
  have hLF := hP.lowerFeasible_nonempty_isCompact hx
  obtain ⟨_, y_pen, hy_pen, hpen_obj⟩ :=
    penalizedCoupledOptimistic_isFeasible_of_isCompact (Nat.cast_nonneg κ_nat) hx hLF.1 hLF.2
  have hviol_pos : 0 < couplingViolation P.toReal x y_pen :=
    lt_of_le_of_ne (couplingViolation_nonneg P.toReal x y_pen) (Ne.symm fun h0 ↦ hnot
      (P.toReal.isFeasible_and_exists_attains_of_isCompact
        hx hLF.1 hLF.2 ⟨y_pen, hy_pen, couplingViolation_eq_zero_iff.mp h0⟩).1)
  rw [hpen_obj]
  obtain ⟨q_u, p_u, _, hqD, hp, hpm_pen, hsound⟩ :=
    exists_kkt_piece_of_mem_lowerArgmin P hP hx hy_pen
  obtain ⟨haug_M, haug_r⟩ := augPolyMat_rhs_entry_bound P hqD hp
  have hcoupl_slack (i : μ_c) :
      (augPolyRhs PZ p_u (.inr i) : ℝ) ≤
        ((augPolyMat PZ q_u p_u).map (Int.cast : ℤ → ℝ) *ᵥ Sum.elim x y_pen) (.inr i) +
          (Q₀ : ℝ) * couplingViolation P.toReal x y_pen := by
    have hvmul := mul_le_mul_of_nonneg_left (le_couplingViolation P.toReal x y_pen i) hQ₀_R_pos.le
    have hai : (PZ.a i : ℝ) = (Q₀ : ℝ) * P.toReal.a i := congrFun haZ_c i
    have hAi : (PZ.A.map (Int.cast : ℤ → ℝ) *ᵥ x) i = (Q₀ : ℝ) * (P.toReal.A *ᵥ x) i := by
      have hrow (j) : (PZ.A i j : ℝ) = (Q₀ : ℝ) * P.toReal.A i j := congrFun (congrFun hAZ_c i) j
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.mul_sum, hrow, mul_assoc]
    have hBi : (PZ.B.map (Int.cast : ℤ → ℝ) *ᵥ y_pen) i =
        (Q₀ : ℝ) * (P.toReal.B *ᵥ y_pen) i := by
      have hrow (j) : (PZ.B i j : ℝ) = (Q₀ : ℝ) * P.toReal.B i j := congrFun (congrFun hBZ_c i) j
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.mul_sum, hrow, mul_assoc]
    obtain ⟨hr_eq, hM_eq⟩ :=
      augPoly_row_inr_eq (P := P) (q₀ := q_u) (p₀ := p_u) (x := x) (y := y_pen) i
    rw [hr_eq, hM_eq]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, mul_sub] at hvmul hAi hBi ⊢; linarith
  by_cases hcoupl_feas : ∃ z : ι_x ⊕ ι_y → ℝ,
      (fun r ↦ (augPolyRhs PZ p_u r : ℝ)) ≤ (augPolyMat PZ q_u p_u).map (Int.cast : ℤ → ℝ) *ᵥ z
  · obtain ⟨M_stand, hM_stand⟩ := hunc_bdd
    obtain ⟨z_star, u_star, hz_star_feas, _, hu_star_eq, hu_star_bnd, hstrong⟩ :=
      exists_poly_int_dual_bound_of_ineq_real_rhs (r := fun r ↦ (augPolyRhs PZ p_u r : ℝ))
        (δ := (Q₀ : ℝ) * M_stand) (bUBound_pos P) haug_M (cdVec_natAbs_le P) hcoupl_feas
        (fun z hz ↦ by
          obtain ⟨hx', hyC'⟩ := augPoly_sound hsound hz
          rw [cdVec_dotProduct]
          exact mul_le_mul_of_nonneg_left (hM_stand _ hx' _ hyC'.1) hQ₀_R_pos.le)
    obtain ⟨hx_s, hy_sC⟩ := augPoly_sound hsound hz_star_feas
    have hLF_s := hP.lowerFeasible_nonempty_isCompact hx_s
    obtain ⟨hx_s_feas, _, _, _, _⟩ :=
      P.toReal.isFeasible_and_exists_attains_of_isCompact hx_s hLF_s.1 hLF_s.2 ⟨_, hy_sC⟩
    have hopt_le_s : P.toReal.optValue ≤
        P.toReal.c ⬝ᵥ (fun j ↦ z_star (.inl j)) + P.toReal.d ⬝ᵥ (fun k ↦ z_star (.inr k)) :=
      (csInf_le (coupled_bddBelow_feasible P hP) ⟨_, hx_s_feas, rfl⟩).trans
        (P.toReal.objective_le_of_mem_coupledLowerArgmin hx_s_feas hy_sC)
    have hweak := weak_duality_slack_bound (fun k ↦ (hu_star_bnd k).1) hu_star_eq hstrong
      (z := Sum.elim x y_pen) (ε := couplingViolation P.toReal x y_pen)
      (Q₀ := (Q₀ : ℝ)) (κ_R := ((κ_nat - 1 : ℕ) : ℝ)) (augPoly_row_inl hpm_pen)
      hcoupl_slack hviol_pos.le
      (by
        have hcard_v : Fintype.card (ι_x ⊕ ι_y) = vxyDim P := Fintype.card_sum
        have hW_le : (Fintype.card μ_c : ℝ) * (Q₀ : ℝ) * (wGlobalBound P : ℝ) ≤
            ((κ_nat - 1 : ℕ) : ℝ) := by exact_mod_cast hκ_W
        calc ∑ i : μ_c, (Q₀ : ℝ) * u_star (.inr i)
            ≤ ∑ _ : μ_c, (Q₀ : ℝ) * (wGlobalBound P : ℝ) := Finset.sum_le_sum fun i _ ↦
                mul_le_mul_of_nonneg_left
                  (by have := (hu_star_bnd (.inr i)).2; rwa [hcard_v] at this) (Nat.cast_nonneg Q₀)
          _ = (Fintype.card μ_c : ℝ) * (Q₀ : ℝ) * (wGlobalBound P : ℝ) := by simp [mul_assoc]
          _ ≤ ((κ_nat - 1 : ℕ) : ℝ) := hW_le)
    rw [cdVec_dotProduct, cdVec_dotProduct] at hweak
    simp only [Sum.elim_inl, Sum.elim_inr] at hweak
    have hpos : 0 < (2 * uBound P + 1) * qGapBound P := Nat.mul_pos (by omega) hQ_gap_pos
    have hκ_sub : ((κ_nat - 1 : ℕ) : ℝ) + 1 = (κ_nat : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel (show 1 ≤ κ_nat by omega)
    have hQ1 : (1 : ℝ) ≤ (Q₀ : ℝ) := by exact_mod_cast hQ₀_pos
    have h1 := le_mul_of_one_le_left hviol_pos.le hQ1
    have h2 := le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg (κ_nat - 1)) hviol_pos.le) hQ1
    have hweak' : (Q₀ : ℝ) * (P.toReal.c ⬝ᵥ (fun j ↦ z_star (.inl j)) +
        P.toReal.d ⬝ᵥ (fun k ↦ z_star (.inr k))) <
        (Q₀ : ℝ) * (P.toReal.c ⬝ᵥ x + P.toReal.d ⬝ᵥ y_pen +
          (κ_nat : ℝ) * couplingViolation P.toReal x y_pen) := by
      dsimp [Q₀] at hweak h1 h2 ⊢
      have hmul_κ : (commonDenom P : ℝ) *
            (((κ_nat - 1 : ℕ) : ℝ) * couplingViolation P.toReal x y_pen) +
          (commonDenom P : ℝ) * couplingViolation P.toReal x y_pen =
          (commonDenom P : ℝ) * ((κ_nat : ℝ) * couplingViolation P.toReal x y_pen) := by
        rw [← mul_add, hκ_sub.symm, add_mul, one_mul]
      change (commonDenom P : ℝ) *
          ((P.toReal.c ⬝ᵥ fun j ↦ z_star (.inl j)) + (P.toReal.d ⬝ᵥ fun k ↦ z_star (.inr k))) ≤
        (commonDenom P : ℝ) * (P.toReal.c ⬝ᵥ x + P.toReal.d ⬝ᵥ y_pen) +
          ((κ_nat - 1 : ℕ) : ℝ) * couplingViolation P.toReal x y_pen at hweak
      linarith [hviol_pos, hmul_κ, mul_add (commonDenom P : ℝ)
        (P.toReal.c ⬝ᵥ x + P.toReal.d ⬝ᵥ y_pen) ((κ_nat : ℝ) * couplingViolation P.toReal x y_pen)]
    exact hopt_le_s.trans_lt (lt_of_mul_lt_mul_left hweak' hQ₀_R_pos.le)
  · let gapMat : Matrix ((((μ_u ⊕ μ_l) ⊕ Unit) ⊕ μ_c) ⊕ Unit) ((ι_x ⊕ ι_y) ⊕ Unit) ℤ :=
      Matrix.of (Sum.elim
        (Sum.elim (fun r ↦ Sum.elim (polyMat PZ q_u p_u r) (fun _ ↦ 0))
          (fun i ↦ Sum.elim (Sum.elim (PZ.A i) (PZ.B i)) (fun _ ↦ (Q₀ : ℤ))))
        (fun _ ↦ Sum.elim 0 (fun _ ↦ 1)))
    let gapRhs : (((μ_u ⊕ μ_l) ⊕ Unit) ⊕ μ_c) ⊕ Unit → ℤ := Sum.elim (augPolyRhs PZ p_u) (fun _ ↦ 0)
    have hL2 := P.two_le_bitSize
    have hQ₀_le_Bu : Q₀ ≤ bUBound P := ((commonDenom_le_two_pow_bitSize P).trans
      (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))).trans (b₀Bound_le_bUBound P)
    have hgap_M : ∀ r w, (gapMat r w).natAbs ≤ bUBound P := fun r w ↦ match r, w with
      | .inl (.inl r), .inl w => haug_M (.inl r) w
      | .inl (.inl _), .inr _ => Nat.zero_le _
      | .inl (.inr i), .inl w => haug_M (.inr i) w
      | .inl (.inr _), .inr _ => hQ₀_le_Bu
      | .inr _, .inl _ => Nat.zero_le _
      | .inr _, .inr _ => bUBound_pos P
    have hgap_r : ∀ r, (gapRhs r).natAbs ≤ bUBound P := fun r ↦ match r with
      | .inl r => haug_r r | .inr _ => Nat.zero_le _
    have hgap_feas_iff (w : (ι_x ⊕ ι_y) ⊕ Unit → ℝ) :
        (fun r ↦ (gapRhs r : ℝ)) ≤ gapMat.map (Int.cast : ℤ → ℝ) *ᵥ w ↔
          (fun r ↦ (augPolyRhs PZ p_u r : ℝ)) ≤
            (augPolyMat PZ q_u p_u).map (Int.cast : ℤ → ℝ) *ᵥ
              Sum.elim (fun j ↦ w (.inl (.inl j))) (fun k ↦ w (.inl (.inr k))) +
            Sum.elim (0 : (μ_u ⊕ μ_l) ⊕ Unit → ℝ) (fun _ : μ_c ↦ (Q₀ : ℝ) * w (.inr ())) ∧
          0 ≤ w (.inr ()) := by
      have hunit : (default : Unit) = () := rfl
      simp only [Pi.le_def, Pi.add_apply, Sum.forall, gapRhs, gapMat, augPolyRhs_def,
        augPolyMat_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.map_apply,
        Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Int.cast_zero, zero_mul,
        Int.cast_natCast, Finset.sum_const_zero, add_zero, zero_add, Finset.univ_unique,
        Finset.sum_singleton, hunit, Int.cast_one, one_mul]; tauto
    have hw0_feas : (fun r ↦ (gapRhs r : ℝ)) ≤ gapMat.map (Int.cast : ℤ → ℝ) *ᵥ
        Sum.elim (Sum.elim x y_pen) (fun _ ↦ couplingViolation P.toReal x y_pen) :=
      (hgap_feas_iff _).mpr ⟨fun r ↦ match r with
        | .inl r' => by simpa using augPoly_row_inl hpm_pen r'
        | .inr i => by simpa using hcoupl_slack i, couplingViolation_nonneg P.toReal x y_pen⟩
    obtain ⟨w_g, q_g, p_g, hw_g_feas, hw_g_min, hq_g1, hq_gB, _, hw_g_eq⟩ :=
      exists_int_ratio_primal_optimal_of_ineq_bddBelow_int (M_Z := gapMat) (r_Z := gapRhs)
        (c := Sum.elim 0 (fun _ ↦ (1 : ℝ))) (δ := 0) (bUBound_pos P) hgap_M hgap_r
        ⟨_, hw0_feas⟩ (fun w hw ↦ by
          have h0 := ((hgap_feas_iff w).mp hw).2; simpa [dotProduct, Fintype.sum_sum_type] using h0)
    obtain ⟨hw_g_aug, hw_g_nonneg⟩ := (hgap_feas_iff w_g).mp hw_g_feas
    have hw_g_pos : 0 < w_g (.inr ()) :=
      lt_of_le_of_ne hw_g_nonneg (Ne.symm fun h0 ↦ hcoupl_feas
        ⟨Sum.elim (fun j ↦ w_g (.inl (.inl j))) (fun k ↦ w_g (.inl (.inr k))), fun r ↦ by
          have hr := hw_g_aug r; simp only [h0, mul_zero, Pi.add_apply] at hr
          rcases r with r' | i <;> simpa using hr⟩)
    have hpg_pos : 1 ≤ p_g (.inr ()) := by
      have h1 : (0 : ℝ) < (p_g (.inr ()) : ℝ) / (q_g : ℝ) := hw_g_eq (.inr ()) ▸ hw_g_pos
      have h2 : (0 : ℤ) < p_g (.inr ()) := by
        exact_mod_cast (div_pos_iff_of_pos_right (Nat.cast_pos.mpr (by omega))).mp h1
      omega
    have hcard_gap : Fintype.card ((((μ_u ⊕ μ_l) ⊕ Unit) ⊕ μ_c) ⊕ Unit) = rcDim P + 1 := by
      simp [rcDim]
    have hviol_ge : (1 : ℝ) / (qGapBound P : ℝ) ≤ couplingViolation P.toReal x y_pen := by
      have hmin_le := hw_g_min _ hw0_feas
      simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
        zero_mul, Finset.sum_const_zero, zero_add, Finset.univ_unique, Finset.sum_singleton,
        one_mul, hw_g_eq] at hmin_le
      have hq_le : (q_g : ℝ) ≤ (qGapBound P : ℝ) := by
        rw [hcard_gap] at hq_gB; exact_mod_cast hq_gB
      have hq_pos : (0 : ℝ) < (q_g : ℝ) := Nat.cast_pos.mpr (by omega)
      calc _ ≤ (1 : ℝ) / (q_g : ℝ) := one_div_le_one_div_of_le hq_pos hq_le
        _ ≤ (p_g (.inr ()) : ℝ) / (q_g : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hpg_pos) hq_pos.le
        _ ≤ couplingViolation P.toReal x y_pen := hmin_le
    have hκ_ge : (((2 * uBound P + 1) * qGapBound P : ℕ) : ℝ) ≤ (κ_nat : ℝ) := by
      exact_mod_cast hκ_gap
    have hQ_gap_R_pos : (0 : ℝ) < (qGapBound P : ℝ) := Nat.cast_pos.mpr hQ_gap_pos
    have hpen_term : 2 * (uBound P : ℝ) + 1 ≤ (κ_nat : ℝ) * couplingViolation P.toReal x y_pen := by
      calc _ = (((2 * uBound P + 1) * qGapBound P : ℕ) : ℝ) * ((1 : ℝ) / (qGapBound P : ℝ)) := by
            push_cast; field_simp [hQ_gap_R_pos.ne']
        _ ≤ _ := mul_le_mul hκ_ge hviol_ge (by positivity) (Nat.cast_nonneg _)
    have hlb := neg_cramer_bound_le_objective_of_mem_lowerArgmin P hP hunc_bdd hx hy_pen
    have hub := optValue_le_cramer_bound P hP hfeas hunc_bdd
    linarith

private lemma kappaNat_ratEntryBitSize_le (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ) :
    ratEntryBitSize (kappaNat P : ℚ) ≤ 32 * P.bitSize ^ 3 + 12 := by
  let L : ℕ := P.bitSize
  have hL2 : 2 ≤ L := P.two_le_bitSize
  have hL_sq : L ≤ L ^ 2 := Nat.le_self_pow (by omega) L
  have hL_cu : L ^ 2 ≤ L ^ 3 := by nlinarith
  have hbit : L = Fintype.card ι_x + Fintype.card ι_y + Fintype.card μ_u + Fintype.card μ_c +
      Fintype.card μ_l + 2 + ratMatBitSize P.G + ratVecBitSize P.g + ratVecBitSize P.c +
      ratVecBitSize P.d + ratVecBitSize P.f + ratMatBitSize P.A + ratMatBitSize P.B +
      ratVecBitSize P.a + ratMatBitSize P.C + ratMatBitSize P.D + ratVecBitSize P.b := P.bitSize_def
  have hD₁_le : d₁Bound P ≤ 2 ^ (3 * L ^ 2) := by
    have h2 : Fintype.card ι_y ^ 2 ≤ L ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h3 : (2 * L) * Fintype.card ι_y ≤ 2 * L ^ 2 := by nlinarith
    calc _ = 2 ^ (Fintype.card ι_y ^ 2 + (2 * L) * Fintype.card ι_y) := by
          dsimp [d₁Bound, b₀Bound]; rw [← pow_mul, ← pow_add]
      _ ≤ 2 ^ (3 * L ^ 2) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  have hBu_le : bUBound P ≤ 2 ^ (6 * L ^ 2) := by
    have hpow_l : Fintype.card μ_l + 1 ≤ 2 ^ L :=
      Nat.succ_le_of_lt (Nat.lt_two_pow_self.trans_le (by gcongr; omega))
    calc bUBound P ≤ 2 ^ L * 2 ^ (3 * L ^ 2) * 2 ^ (2 * L) := by dsimp [bUBound, b₀Bound]; gcongr
      _ = 2 ^ (L + 3 * L ^ 2 + 2 * L) := by simp only [← pow_add]
      _ ≤ 2 ^ (6 * L ^ 2) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  have hRc_le : rcDim P ≤ L := by dsimp [rcDim]; omega
  have hV_le : vxyDim P ≤ L := by dsimp [vxyDim]; omega
  have hQgap_le : qGapBound P ≤ 2 ^ (14 * L ^ 3) := by
    have hsq : (rcDim P + 1) ^ 2 ≤ 4 * L ^ 2 := by nlinarith
    have h4L : 4 * L ^ 2 ≤ 2 * L ^ 3 := by nlinarith
    calc _ ≤ 2 ^ (4 * L ^ 2) * (2 ^ (6 * L ^ 2)) ^ (2 * L) := by
          dsimp [qGapBound]; have : 1 ≤ 2 ^ (6 * L ^ 2) := Nat.one_le_two_pow; gcongr; omega
      _ = 2 ^ (4 * L ^ 2 + 12 * L ^ 3) := by rw [← pow_mul, ← pow_add]; ring_nf
      _ ≤ 2 ^ (14 * L ^ 3) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  have hCvert_le : cVertBound P ≤ qGapBound P := by
    dsimp [cVertBound, qGapBound]; have := bUBound_pos P; gcongr <;> omega
  have hUL_le : uBound P ≤ 2 ^ (18 * L ^ 3) := by
    have hVB : vxyDim P * bUBound P ≤ 2 ^ (7 * L ^ 2) := by
      have hv : vxyDim P ≤ 2 ^ L := Nat.lt_two_pow_self.le.trans (by gcongr)
      calc _ ≤ 2 ^ L * 2 ^ (6 * L ^ 2) := Nat.mul_le_mul hv hBu_le
        _ = 2 ^ (L + 6 * L ^ 2) := by rw [← pow_add]
        _ ≤ 2 ^ (7 * L ^ 2) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    have h7L : 7 * L ^ 2 ≤ 4 * L ^ 3 := by nlinarith
    calc _ ≤ 2 ^ (7 * L ^ 2) * 2 ^ (14 * L ^ 3) := by
          dsimp [uBound]; exact Nat.mul_le_mul hVB (hCvert_le.trans hQgap_le)
      _ = 2 ^ (7 * L ^ 2 + 14 * L ^ 3) := by rw [← pow_add]
      _ ≤ 2 ^ (18 * L ^ 3) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  have hW_le : max (d₁Bound P) (wGlobalBound P) ≤ 2 ^ (14 * L ^ 3) := by
    refine max_le (hD₁_le.trans (Nat.pow_le_pow_right Nat.zero_lt_two (by nlinarith))) ?_
    have hVsq : vxyDim P ^ 2 ≤ L ^ 2 := Nat.pow_le_pow_left hV_le 2
    calc _ ≤ 2 ^ (L ^ 2) * (2 ^ (6 * L ^ 2)) ^ L := by
          dsimp [wGlobalBound]; have : 1 ≤ 2 ^ (6 * L ^ 2) := Nat.one_le_two_pow; gcongr
      _ = 2 ^ (L ^ 2 + 6 * L ^ 3) := by rw [← pow_mul, ← pow_add]; ring_nf
      _ ≤ 2 ^ (14 * L ^ 3) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  have hκ_le : kappaNat P ≤ 2 ^ (32 * L ^ 3 + 8) := by
    have hmc : Fintype.card μ_c ≤ 2 ^ L := Nat.lt_two_pow_self.le.trans (by gcongr; omega)
    have h1 : Fintype.card μ_c * commonDenom P * max (d₁Bound P) (wGlobalBound P) ≤
        2 ^ (32 * L ^ 3 + 2) := by
      calc _ ≤ 2 ^ L * 2 ^ L * 2 ^ (14 * L ^ 3) := by
            have := commonDenom_le_two_pow_bitSize P; gcongr
        _ = 2 ^ (L + L + 14 * L ^ 3) := by simp only [← pow_add]
        _ ≤ 2 ^ (32 * L ^ 3 + 2) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    have h2 : (2 * uBound P + 1) * qGapBound P ≤ 2 ^ (32 * L ^ 3 + 2) := by
      have : 1 ≤ 2 ^ (18 * L ^ 3) := Nat.one_le_two_pow
      have h4 : 4 * 2 ^ (18 * L ^ 3) = 2 ^ (18 * L ^ 3 + 2) := by ring
      calc _ ≤ 2 ^ (18 * L ^ 3 + 2) * 2 ^ (14 * L ^ 3) := Nat.mul_le_mul (by omega) hQgap_le
        _ = 2 ^ (32 * L ^ 3 + 2) := by rw [← pow_add]; ring_nf
    calc _ ≤ 4 * 2 ^ (32 * L ^ 3 + 2) := by
          dsimp [kappaNat]; have : 1 ≤ 2 ^ (32 * L ^ 3 + 2) := Nat.one_le_two_pow; omega
      _ = 2 ^ (32 * L ^ 3 + 4) := by ring
      _ ≤ 2 ^ (32 * L ^ 3 + 8) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  rw [ratEntryBitSize_def, Rat.num_natCast, Int.natAbs_natCast, Rat.den_natCast]
  have hlog : Nat.log2 (kappaNat P) ≤ 32 * L ^ 3 + 8 := by
    rw [Nat.log2_eq_log_two]
    exact (Nat.log_mono_right hκ_le).trans_eq (Nat.log_pow Nat.one_lt_two _)
  change Nat.log2 (kappaNat P) + Nat.log2 1 + 3 ≤ 32 * L ^ 3 + 12
  have : Nat.log2 1 = 0 := rfl; omega

end Helpers

/-- For any rational `CoupledOptimisticBilevel` problem `P` satisfying standing assumptions
(i)–(iii), admitting a bilevel-feasible leader decision, and satisfying uncoupled lower boundedness
over `x ∈ P.toReal.upperSet` and `y ∈ P.toReal.lowerArgmin x`, there exists `κ : ℚ` with
`0 < κ` and `ratEntryBitSize κ ≤ 32 * P.bitSize ^ 3 + 12` such that `P.toReal` and
`(penalizedCoupledOptimistic P κ).toReal` have identical global optima and optimal values. -/
theorem exists_poly_penalty_coupledOptimistic_eq {ι_x ι_y μ_u μ_c μ_l : Type*}
    [Fintype ι_x] [Fintype ι_y] [Fintype μ_u] [Fintype μ_c] [Fintype μ_l]
    (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ)
    (hP : P.SatisfiesStandingAssumptions) (hfeas : ∃ x, P.toReal.IsFeasible x)
    (hunc_bdd : ∃ M : ℝ, ∀ x ∈ P.toReal.upperSet, ∀ y ∈ P.toReal.lowerArgmin x,
      M ≤ P.toReal.c ⬝ᵥ x + P.toReal.d ⬝ᵥ y) :
    ∃ κ : ℚ, 0 < κ ∧ ratEntryBitSize κ ≤ 32 * P.bitSize ^ 3 + 12 ∧
      P.toReal.globalOptima = (penalizedCoupledOptimistic P κ).toReal.globalOptima ∧
      P.toReal.optValue = (penalizedCoupledOptimistic P κ).toReal.optValue ∧
      P.toReal.optValueEReal = (penalizedCoupledOptimistic P κ).toReal.optValueEReal := by
  classical
  let κ_nat : ℕ := kappaNat P
  have hκ_pos : 0 < (κ_nat : ℚ) := Nat.cast_pos.mpr (by dsimp [κ_nat, kappaNat]; omega)
  have hP_bdd := coupled_bddBelow_feasible P hP
  have h_global_pen_strict_or_eq : ∀ x ∈ P.toReal.upperSet,
      (P.toReal.IsFeasible x →
        (penalizedCoupledOptimistic P.toReal (κ_nat : ℝ)).objective x = P.toReal.objective x) ∧
      (¬ P.toReal.IsFeasible x →
        P.toReal.optValue < (penalizedCoupledOptimistic P.toReal (κ_nat : ℝ)).objective x) := by
    intro x hx
    have hmaxL := Nat.mul_le_mul_left (Fintype.card μ_c * commonDenom P)
      (Nat.le_max_left (d₁Bound P) (wGlobalBound P))
    have hmaxR := Nat.mul_le_mul_left (Fintype.card μ_c * commonDenom P)
      (Nat.le_max_right (d₁Bound P) (wGlobalBound P))
    refine ⟨fun hxf ↦ penalized_objective_eq_of_isFeasible P hP ?_ hxf, fun hnot ↦
      optValue_lt_penalized_objective_of_not_isFeasible P hP hfeas hunc_bdd hx hnot
        (by dsimp [κ_nat, kappaNat]; omega) (by dsimp [κ_nat, kappaNat]; omega)⟩
    exact_mod_cast (show Fintype.card μ_c * commonDenom P * d₁Bound P ≤ κ_nat by
      dsimp [κ_nat, kappaNat]; omega)
  have h_global_pen_ge : ∀ x ∈ P.toReal.upperSet,
      P.toReal.optValue ≤ (penalizedCoupledOptimistic P.toReal (κ_nat : ℝ)).objective x := by
    intro x hx; by_cases hxf : P.toReal.IsFeasible x
    · rw [(h_global_pen_strict_or_eq x hx).1 hxf]; exact csInf_le hP_bdd ⟨x, hxf, rfl⟩
    · exact ((h_global_pen_strict_or_eq x hx).2 hxf).le
  have hpen_feas_of {x'} (hx' : P.toReal.IsFeasible x') :
      (penalizedCoupledOptimistic P.toReal (κ_nat : ℝ)).IsFeasible x' :=
    (penalizedCoupledOptimistic_isFeasible_of_isCompact (Nat.cast_nonneg κ_nat) hx'.1
      (hP.lowerFeasible_nonempty_isCompact hx'.1).1
      (hP.lowerFeasible_nonempty_isCompact hx'.1).2).1
  obtain ⟨x₀, hx₀⟩ := hfeas
  have h_eq_globalOptima :
      P.toReal.globalOptima = (penalizedCoupledOptimistic P (κ_nat : ℚ)).toReal.globalOptima := by
    rw [penalizedCoupledOptimistic_toReal, Rat.cast_natCast]; ext x
    simp only [CoupledOptimisticBilevel.mem_globalOptima_iff,
      CoupledOptimisticBilevel.isGloballyOptimal_iff,
      UncoupledOptimisticBilevel.mem_globalOptima_iff,
      UncoupledOptimisticBilevel.isGloballyOptimal_iff]
    refine ⟨fun ⟨hxf, hopt⟩ ↦ ⟨hpen_feas_of hxf, fun x' hx' ↦ ?_⟩, fun ⟨hxf_pen, hopt_pen⟩ ↦ ?_⟩
    · rw [(h_global_pen_strict_or_eq x hxf.1).1 hxf,
        P.toReal.objective_eq_optValue_of_isGloballyOptimal ⟨hxf, hopt⟩]
      exact h_global_pen_ge x' hx'.1
    · have hxf : P.toReal.IsFeasible x := by
        by_contra hnot; have hgt := (h_global_pen_strict_or_eq x hxf_pen.1).2 hnot
        have hle_opt : (penalizedCoupledOptimistic P.toReal (κ_nat : ℝ)).objective x ≤
            P.toReal.optValue := by
          refine le_csInf ⟨P.toReal.objective x₀, x₀, hx₀, rfl⟩ ?_; rintro _ ⟨x', hx', rfl⟩
          rw [← (h_global_pen_strict_or_eq x' hx'.1).1 hx']; exact hopt_pen x' (hpen_feas_of hx')
        linarith
      refine ⟨hxf, fun x' hx' ↦ ?_⟩
      rw [← (h_global_pen_strict_or_eq x hxf.1).1 hxf, ← (h_global_pen_strict_or_eq x' hx'.1).1 hx']
      exact hopt_pen x' (hpen_feas_of hx')
  have h_eq_optValue :
      P.toReal.optValue = (penalizedCoupledOptimistic P (κ_nat : ℚ)).toReal.optValue := by
    rw [penalizedCoupledOptimistic_toReal, Rat.cast_natCast, P.toReal.optValue_def,
      (penalizedCoupledOptimistic P.toReal (κ_nat : ℝ)).optValue_def]
    refine le_antisymm ?_ ?_
    · refine le_csInf ⟨(penalizedCoupledOptimistic P.toReal (κ_nat : ℝ)).objective x₀,
        x₀, hpen_feas_of hx₀, rfl⟩ ?_; rintro _ ⟨x', hx', rfl⟩; exact h_global_pen_ge x' hx'.1
    · refine le_csInf ⟨P.toReal.objective x₀, x₀, hx₀, rfl⟩ ?_; rintro _ ⟨x', hx', rfl⟩
      rw [← (h_global_pen_strict_or_eq x' hx'.1).1 hx']
      refine csInf_le ⟨P.toReal.optValue, ?_⟩ ⟨x', hpen_feas_of hx', rfl⟩
      rintro _ ⟨x'', hx'', rfl⟩; exact h_global_pen_ge x'' hx''.1
  have h_eq_optValueEReal :
      P.toReal.optValueEReal = (penalizedCoupledOptimistic P (κ_nat : ℚ)).toReal.optValueEReal := by
    rw [penalizedCoupledOptimistic_toReal, Rat.cast_natCast, P.toReal.optValueEReal_def,
      (penalizedCoupledOptimistic P.toReal (κ_nat : ℝ)).optValueEReal_def]
    refine le_antisymm ?_ ?_
    · refine le_sInf ?_; rintro _ ⟨x', hx', rfl⟩; obtain ⟨M_stand, hM_stand⟩ := hP_bdd
      have hne_top : P.toReal.optValueEReal ≠ ⊤ :=
        ne_top_of_le_ne_top (EReal.coe_ne_top _) (sInf_le ⟨x₀, hx₀, rfl⟩)
      have hne_bot : P.toReal.optValueEReal ≠ ⊥ := ne_of_gt (lt_of_lt_of_le
        (EReal.bot_lt_coe M_stand) (le_sInf fun _ ⟨x'', hx'', h⟩ ↦
          h ▸ EReal.coe_le_coe_iff.mpr (hM_stand ⟨x'', hx'', rfl⟩)))
      have her_eq := (EReal.coe_toReal hne_top hne_bot).symm
      have her_le : P.toReal.optValueEReal ≤ (P.toReal.optValue : EReal) := by
        rw [her_eq, EReal.coe_le_coe_iff, P.toReal.optValue_def]
        refine le_csInf ⟨P.toReal.objective x₀, x₀, hx₀, rfl⟩ ?_; rintro _ ⟨x'', hx'', rfl⟩
        rw [← EReal.coe_le_coe_iff, ← her_eq]; exact sInf_le ⟨x'', hx'', rfl⟩
      exact her_le.trans (EReal.coe_le_coe_iff.mpr (h_global_pen_ge x' hx'.1))
    · refine le_sInf ?_; rintro _ ⟨x', hx', rfl⟩; dsimp only
      rw [← (h_global_pen_strict_or_eq x' hx'.1).1 hx']; exact sInf_le ⟨x', hpen_feas_of hx', rfl⟩
  exact ⟨(κ_nat : ℚ), hκ_pos, kappaNat_ratEntryBitSize_le P,
    h_eq_globalOptima, h_eq_optValue, h_eq_optValueEReal⟩

end PolyPenalty

end Papers.arxiv_2503_01563

end
