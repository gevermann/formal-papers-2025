module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Selin Ahipasaoglu, Stefano Cipolla, Jacek
   Gondzio, "A column generation approach to exact experimental design", arXiv:2507.03210,
   https://arxiv.org/abs/2507.03210. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_03210.Duality

/-!
# Harman–Pronzato Threshold, Support Elimination, and Ellipsoid Partition Geometry

Formalizes, under standard Lean axioms, the Harman–Pronzato support-elimination theory for the
continuous limit $D$-optimal design problem `(MP)` and its MVEE dual `(DMP)`:

1. **Restricted master problems `(RMP)`–`(DRMP)` and pricing violations**:
   Zero-extension feasibility and objective monotonicity
   (`fisherMatrix_submatrixCols_eq_zeroExtend`, `primalObj_submatrixCols_le_optimal`,
   `rank_submatrixCols_of_subset`, `primalObj_rmp_mono_of_subset`), pricing-violation APIs
   (`pricingViolationOn_*`, `pricingViolation_*`), KKT/dual-optimality characterizations
   (`pricingViolation_eq_zero_iff_isDualOptimal`,
   `pricingViolation_eq_zero_iff_isKKTPair_zeroExtend`), and strict primal objective ascent
   (`primalObj_lt_of_violated_mem`).
2. **Harman–Pronzato threshold, support elimination, and ellipsoid partition geometry**:
   Threshold properties of `harmanPronzatoConst`, ellipsoid boundary bound
   (`quadForm_ge_harmanPronzatoConst_of_contact`), support elimination
   (`eq_zero_of_isPrimalOptimal_of_lt_harmanPronzatoConst`,
   `eq_zero_of_isPrimalOptimal_of_meetsHPCondition`), threshold-monotonicity implications, and
   the three-way ellipsoid partition of $\mathbb{R}^n$ (`hpRegions_pairwise_disjoint`,
   `hpRegions_union_eq_univ`).

## Source correspondence

From `Exact_D_Optimal_Revision.tex`:
- Section 3.2 (lines 378–412): `\label{eq:ED_Primal_Restricted}`, `\label{eq:entering_support}`.
- Section 3.3 (`\label{HPconstant}`, lines 465–537): Harman–Pronzato (2007) Thm. 2,
  Definition 2, Remark 4, and Figure 3.

## Formalization notes

None in the sections formalized here.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2507_03210

/-! ### 1. Restricted Master Problems `(RMP)`–`(DRMP)` and Pricing Violations -/

section RestrictedMasterAndPricing

@[simp]
theorem col_submatrixCols {n : ℕ} {κ : Type*} (X : Matrix (Fin n) κ ℝ) (M_bar : Finset κ)
    (i : M_bar) : col (submatrixCols (M_bar := M_bar) X) i = col X i.1 := by
  rw [submatrixCols_def, col_submatrix_subtype]

/-- Zero-extending a primal-feasible weight vector on `M_bar` yields a primal-feasible weight
vector on the full index set `κ`. -/
theorem IsPrimalFeasible.zeroExtend {κ : Type*} [Fintype κ] [DecidableEq κ]
    {M_bar : Finset κ} {u_bar : M_bar → ℝ} (hu : IsPrimalFeasible u_bar) :
    IsPrimalFeasible (Papers.arxiv_2507_03210.zeroExtend M_bar u_bar) :=
  (isPrimalFeasible_zeroExtend_iff M_bar u_bar).mpr hu

/-- The Fisher matrix of `u_bar` on `submatrixCols (M_bar := M_bar) X` equals the Fisher matrix of
`zeroExtend M_bar u_bar` on `X`. -/
theorem fisherMatrix_submatrixCols_eq_zeroExtend {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X : Matrix (Fin n) κ ℝ) (M_bar : Finset κ) (u_bar : M_bar → ℝ) :
    fisherMatrix (submatrixCols (M_bar := M_bar) X) u_bar =
      fisherMatrix X (zeroExtend M_bar u_bar) := by
  rw [submatrixCols_def, ← fisherMatrix_zeroExtend]

/-- The primal objective of `u_bar` on `submatrixCols (M_bar := M_bar) X` equals the primal
objective of `zeroExtend M_bar u_bar` on `X`. -/
theorem primalObj_submatrixCols_eq_zeroExtend {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X : Matrix (Fin n) κ ℝ) (M_bar : Finset κ) (u_bar : M_bar → ℝ) :
    primalObj (submatrixCols (M_bar := M_bar) X) u_bar =
      primalObj X (zeroExtend M_bar u_bar) := by
  rw [submatrixCols_def, ← primalObj_zeroExtend]

/-- Every optimal solution `u_bar_star` of `(RMP)` on `M_bar` zero-extends to a feasible solution of
`(MP)` whose objective value is bounded above by the full `(MP)` optimal value. -/
theorem primalObj_submatrixCols_le_optimal {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {X : Matrix (Fin n) κ ℝ} {M_bar : Finset κ} {u_bar_star : M_bar → ℝ} {u_star : κ → ℝ}
    (h_bar : IsPrimalOptimal (submatrixCols (M_bar := M_bar) X) u_bar_star)
    (h_full : IsPrimalOptimal X u_star) :
    primalObj (submatrixCols (M_bar := M_bar) X) u_bar_star =
        primalObj X (zeroExtend M_bar u_bar_star) ∧
      primalObj X (zeroExtend M_bar u_bar_star) ≤ primalObj X u_star := by
  refine ⟨primalObj_submatrixCols_eq_zeroExtend X M_bar u_bar_star, ?_⟩
  refine h_full.primalObj_le h_bar.isPrimalFeasible.zeroExtend ?_
  rw [← fisherMatrix_submatrixCols_eq_zeroExtend]; exact h_bar.posDef

@[simp]
theorem zeroExtend_zeroExtendSub {κ : Type*} [DecidableEq κ] {M₁ M₂ : Finset κ}
    (hsub : M₁ ⊆ M₂) (u₁ : M₁ → ℝ) :
    zeroExtend M₂ (zeroExtendSub (M₂ := M₂) u₁) = zeroExtend M₁ u₁ := by
  ext i
  by_cases hi₁ : i ∈ M₁
  · simp [hsub hi₁, hi₁]
  · by_cases hi₂ : i ∈ M₂ <;> simp [hi₁, hi₂]

private lemma sum_smul_zeroExtendSub {κ E : Type*} [DecidableEq κ] [AddCommMonoid E]
    [Module ℝ E] {M₁ M₂ : Finset κ} {u₁ : M₁ → ℝ} (g : κ → E)
    (h0 : ∀ i : M₁, i.1 ∉ M₂ → u₁ i = 0) :
    ∑ k : M₂, zeroExtendSub (M₂ := M₂) u₁ k • g k.1 = ∑ i : M₁, u₁ i • g i.1 := by
  have h1 : ∑ k : M₂, zeroExtendSub (M₂ := M₂) u₁ k • g k.1 =
      ∑ x ∈ M₂, (if hx : x ∈ M₁ then u₁ ⟨x, hx⟩ else 0) • g x := by
    rw [← Finset.sum_coe_sort M₂]; rfl
  have h2 : (∑ x ∈ M₂, (if hx : x ∈ M₁ then u₁ ⟨x, hx⟩ else 0) • g x) =
      ∑ x ∈ M₁ ∪ M₂, (if hx : x ∈ M₁ then u₁ ⟨x, hx⟩ else 0) • g x := by
    refine Finset.sum_subset Finset.subset_union_right fun x hx hnot ↦ ?_
    rcases Finset.mem_union.mp hx with hx₁ | hx₂
    · simp only [hx₁, ↓reduceDIte, h0 ⟨x, hx₁⟩ hnot, zero_smul]
    · exact (hnot hx₂).elim
  rw [h1, h2, ← Finset.sum_subset Finset.subset_union_left fun x _ hx₁ ↦ by simp [hx₁],
    ← Finset.sum_coe_sort M₁]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [i.2]

theorem fisherMatrix_zeroExtendSub {n : ℕ} {κ : Type*} [DecidableEq κ]
    (X : Matrix (Fin n) κ ℝ) {M₁ M₂ : Finset κ} (hsub : M₁ ⊆ M₂) (u₁ : M₁ → ℝ) :
    fisherMatrix (submatrixCols (M_bar := M₂) X) (zeroExtendSub u₁) =
      fisherMatrix (submatrixCols (M_bar := M₁) X) u₁ := by
  rw [fisherMatrix_eq_sum_elemInfoMatrix, fisherMatrix_eq_sum_elemInfoMatrix]
  simp only [col_submatrixCols]
  exact sum_smul_zeroExtendSub (fun i ↦ ProbabilityTheory.elemInfoMatrix (col X i))
    fun i hi ↦ absurd (hsub i.2) hi

theorem primalObj_zeroExtendSub {n : ℕ} {κ : Type*} [DecidableEq κ]
    (X : Matrix (Fin n) κ ℝ) {M₁ M₂ : Finset κ} (hsub : M₁ ⊆ M₂) (u₁ : M₁ → ℝ) :
    primalObj (submatrixCols (M_bar := M₂) X) (zeroExtendSub u₁) =
      primalObj (submatrixCols (M_bar := M₁) X) u₁ := by
  rw [primalObj_def, primalObj_def, fisherMatrix_zeroExtendSub X hsub u₁]

theorem isPrimalFeasible_zeroExtendSub_iff {κ : Type*} [DecidableEq κ]
    {M₁ M₂ : Finset κ} (hsub : M₁ ⊆ M₂) (u₁ : M₁ → ℝ) :
    IsPrimalFeasible (zeroExtendSub (M₂ := M₂) u₁) ↔ IsPrimalFeasible u₁ := by
  rw [isPrimalFeasible_iff, isPrimalFeasible_iff]
  have hsum : ∑ j : M₂, zeroExtendSub u₁ j = ∑ i : M₁, u₁ i := by
    simpa only [smul_eq_mul, mul_one] using
      sum_smul_zeroExtendSub (M₂ := M₂) (u₁ := u₁) (fun _ ↦ (1 : ℝ))
        fun i hi ↦ absurd (hsub i.2) hi
  rw [hsum]
  refine and_congr_right fun _ ↦ ⟨fun h i ↦ by simpa [i.2] using h ⟨i.1, hsub i.2⟩, fun h j ↦ ?_⟩
  rw [zeroExtendSub_apply]
  split_ifs with hj
  · exact h ⟨j.1, hj⟩
  · exact le_rfl

/-- Subset monotonicity of full row rank: if `M₁ ⊆ M₂` and
`(submatrixCols (M_bar := M₁) X).rank = n`, then `(submatrixCols (M_bar := M₂) X).rank = n`. -/
theorem rank_submatrixCols_of_subset {n : ℕ} {κ : Type*} {X : Matrix (Fin n) κ ℝ}
    {M₁ M₂ : Finset κ} (hsub : M₁ ⊆ M₂)
    (hrank : (submatrixCols (M_bar := M₁) X).rank = n) :
    (submatrixCols (M_bar := M₂) X).rank = n := by
  rw [rank_eq_iff_span_col_eq_top] at hrank ⊢; rw [eq_top_iff, ← hrank]
  exact Submodule.span_mono fun _ ⟨i, hi⟩ ↦ ⟨⟨i.1, hsub i.2⟩, by simpa using hi⟩

/-- If `(submatrixCols (M_bar := M_bar) X).rank = n`, then the full matrix `X` also has row
rank `n`. -/
theorem rank_eq_of_rank_submatrixCols {n : ℕ} {κ : Type*} [Fintype κ]
    {X : Matrix (Fin n) κ ℝ} {M_bar : Finset κ}
    (hrank : (submatrixCols (M_bar := M_bar) X).rank = n) : X.rank = n := by
  rw [rank_eq_iff_span_col_eq_top] at hrank ⊢; rw [eq_top_iff, ← hrank]
  exact Submodule.span_mono fun _ ⟨i, hi⟩ ↦ ⟨i.1, by simpa using hi⟩

/-- Subset monotonicity of optimal `(RMP)` objective values: for `M₁ ⊆ M₂`, the optimal `(RMP)`
objective on `M₁` is at most that on `M₂`. -/
theorem primalObj_rmp_mono_of_subset {n : ℕ} {κ : Type*} [DecidableEq κ]
    {X : Matrix (Fin n) κ ℝ} {M₁ M₂ : Finset κ} (hsub : M₁ ⊆ M₂)
    {u₁ : M₁ → ℝ} {u₂ : M₂ → ℝ}
    (h₁ : IsPrimalOptimal (submatrixCols (M_bar := M₁) X) u₁)
    (h₂ : IsPrimalOptimal (submatrixCols (M_bar := M₂) X) u₂) :
    primalObj (submatrixCols (M_bar := M₁) X) u₁ ≤
      primalObj (submatrixCols (M_bar := M₂) X) u₂ := by
  rw [← primalObj_zeroExtendSub X hsub u₁]
  refine h₂.primalObj_le ((isPrimalFeasible_zeroExtendSub_iff hsub u₁).mpr h₁.isPrimalFeasible) ?_
  rw [fisherMatrix_zeroExtendSub X hsub u₁]; exact h₁.posDef

@[simp]
theorem pricingViolationOn_empty {n : ℕ} {κ : Type*} (X : Matrix (Fin n) κ ℝ)
    (H : Matrix (Fin n) (Fin n) ℝ) : pricingViolationOn X ∅ H = 0 := by
  rw [pricingViolationOn_eq_dPricingViolationOn, ProbabilityTheory.dPricingViolationOn_empty]

theorem pricingViolationOn_le_iff {n : ℕ} {κ : Type*} (X : Matrix (Fin n) κ ℝ) (S : Finset κ)
    (H : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    pricingViolationOn X S H ≤ c ↔
      0 ≤ c ∧ ∀ i ∈ S, col X i ⬝ᵥ (H *ᵥ col X i) - (n : ℝ) ≤ c := by
  rw [pricingViolationOn_def, Finset.fold_max_le]

theorem lt_pricingViolationOn_iff {n : ℕ} {κ : Type*} (X : Matrix (Fin n) κ ℝ) (S : Finset κ)
    (H : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    c < pricingViolationOn X S H ↔
      c < 0 ∨ ∃ i ∈ S, c < col X i ⬝ᵥ (H *ᵥ col X i) - (n : ℝ) := by
  rw [pricingViolationOn_def, Finset.lt_fold_max]

theorem pricingViolationOn_nonneg {n : ℕ} {κ : Type*} (X : Matrix (Fin n) κ ℝ) (S : Finset κ)
    (H : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ pricingViolationOn X S H := by
  rw [pricingViolationOn_eq_dPricingViolationOn]
  exact ProbabilityTheory.dPricingViolationOn_nonneg (col X) S H

theorem sub_le_pricingViolationOn {n : ℕ} {κ : Type*} (X : Matrix (Fin n) κ ℝ) {S : Finset κ}
    (H : Matrix (Fin n) (Fin n) ℝ) {i : κ} (hi : i ∈ S) :
    col X i ⬝ᵥ (H *ᵥ col X i) - (n : ℝ) ≤ pricingViolationOn X S H := by
  rw [pricingViolationOn_eq_dPricingViolationOn]
  simpa only [Fintype.card_fin] using ProbabilityTheory.sub_le_dPricingViolationOn (col X) H hi

theorem pricingViolationOn_mono {n : ℕ} {κ : Type*} (X : Matrix (Fin n) κ ℝ) {S₁ S₂ : Finset κ}
    (hsub : S₁ ⊆ S₂) (H : Matrix (Fin n) (Fin n) ℝ) :
    pricingViolationOn X S₁ H ≤ pricingViolationOn X S₂ H :=
  (pricingViolationOn_le_iff X S₁ H _).mpr
    ⟨pricingViolationOn_nonneg X S₂ H, fun _ hi ↦ sub_le_pricingViolationOn X H (hsub hi)⟩

theorem pricingViolationOn_pos_iff {n : ℕ} {κ : Type*} (X : Matrix (Fin n) κ ℝ) (S : Finset κ)
    (H : Matrix (Fin n) (Fin n) ℝ) :
    0 < pricingViolationOn X S H ↔ ∃ i ∈ S, 0 < col X i ⬝ᵥ (H *ᵥ col X i) - (n : ℝ) := by
  rw [pricingViolationOn_eq_dPricingViolationOn, ProbabilityTheory.dPricingViolationOn_pos_iff,
    Fintype.card_fin]
  simp only [sub_pos]

theorem pricingViolationOn_eq_zero_iff {n : ℕ} {κ : Type*} (X : Matrix (Fin n) κ ℝ) (S : Finset κ)
    (H : Matrix (Fin n) (Fin n) ℝ) :
    pricingViolationOn X S H = 0 ↔ ∀ i ∈ S, col X i ⬝ᵥ (H *ᵥ col X i) ≤ (n : ℝ) := by
  rw [pricingViolationOn_eq_dPricingViolationOn, ProbabilityTheory.dPricingViolationOn_eq_zero_iff,
    Fintype.card_fin]

theorem exists_eq_pricingViolationOn_of_pos {n : ℕ} {κ : Type*} (X : Matrix (Fin n) κ ℝ)
    {S : Finset κ} {H : Matrix (Fin n) (Fin n) ℝ} (hpos : 0 < pricingViolationOn X S H) :
    ∃ i ∈ S, col X i ⬝ᵥ (H *ᵥ col X i) - (n : ℝ) = pricingViolationOn X S H := by
  rw [pricingViolationOn_eq_dPricingViolationOn] at hpos ⊢
  simpa only [Fintype.card_fin] using
    ProbabilityTheory.exists_eq_dPricingViolationOn_of_pos (col X) S H hpos

theorem pricingViolation_nonneg {n : ℕ} {κ : Type*} [Fintype κ] (X : Matrix (Fin n) κ ℝ)
    (H : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ pricingViolation X H := by
  rw [pricingViolation_def]; exact pricingViolationOn_nonneg X Finset.univ H

theorem sub_le_pricingViolation {n : ℕ} {κ : Type*} [Fintype κ] (X : Matrix (Fin n) κ ℝ)
    (H : Matrix (Fin n) (Fin n) ℝ) (i : κ) :
    col X i ⬝ᵥ (H *ᵥ col X i) - (n : ℝ) ≤ pricingViolation X H := by
  rw [pricingViolation_def]; exact sub_le_pricingViolationOn X H (Finset.mem_univ i)

theorem pricingViolation_pos_iff {n : ℕ} {κ : Type*} [Fintype κ] (X : Matrix (Fin n) κ ℝ)
    (H : Matrix (Fin n) (Fin n) ℝ) :
    0 < pricingViolation X H ↔ ∃ i : κ, 0 < col X i ⬝ᵥ (H *ᵥ col X i) - (n : ℝ) := by
  rw [pricingViolation_def, pricingViolationOn_pos_iff]; simp

theorem pricingViolation_eq_zero_iff {n : ℕ} {κ : Type*} [Fintype κ] (X : Matrix (Fin n) κ ℝ)
    (H : Matrix (Fin n) (Fin n) ℝ) :
    pricingViolation X H = 0 ↔ ∀ i : κ, col X i ⬝ᵥ (H *ᵥ col X i) ≤ (n : ℝ) := by
  rw [pricingViolation_def, pricingViolationOn_eq_zero_iff]; simp

theorem pricingViolation_submatrixCols {n : ℕ} {κ : Type*}
    (X : Matrix (Fin n) κ ℝ) (S : Finset κ) (H : Matrix (Fin n) (Fin n) ℝ) :
    pricingViolation (submatrixCols (M_bar := S) X) H = pricingViolationOn X S H := by
  refine le_antisymm ?_ ?_
  · rw [pricingViolation_def, pricingViolationOn_le_iff]
    exact ⟨pricingViolationOn_nonneg X S H, fun i _ ↦ by
      rw [col_submatrixCols]; exact sub_le_pricingViolationOn X H i.2⟩
  · rw [pricingViolationOn_le_iff]
    exact ⟨pricingViolation_nonneg (submatrixCols (M_bar := S) X) H, fun i hi ↦ by
      simpa only [col_submatrixCols] using
        sub_le_pricingViolation (submatrixCols (M_bar := S) X) H ⟨i, hi⟩⟩

/-- Zero pricing violation characterizes KKT optimality of `(zeroExtend M_bar u_bar_star,
H_bar_star)` on the full candidate matrix `X` whenever `(u_bar_star, H_bar_star)` is a KKT pair
for `(RMP)`–`(DRMP)` on `M_bar`. -/
theorem pricingViolation_eq_zero_iff_isKKTPair_zeroExtend {n : ℕ} {κ : Type*}
    [Fintype κ] [DecidableEq κ] {X : Matrix (Fin n) κ ℝ} {M_bar : Finset κ}
    {u_bar_star : M_bar → ℝ} {H_bar_star : Matrix (Fin n) (Fin n) ℝ}
    (hkkt : IsKKTPair (submatrixCols (M_bar := M_bar) X) u_bar_star H_bar_star) :
    pricingViolation X H_bar_star = 0 ↔
      IsKKTPair X (zeroExtend M_bar u_bar_star) H_bar_star := by
  constructor
  · intro hz
    have hqf := (pricingViolation_eq_zero_iff X H_bar_star).mp hz
    refine (isKKTPair_iff X _ H_bar_star).mpr ⟨hkkt.posDef, hqf, ?_, ?_, ?_⟩
    · intro i
      by_cases hi : i ∈ M_bar <;> simp [hi, hkkt.nonneg]
    · intro i
      by_cases hi : i ∈ M_bar
      · simpa only [zeroExtend_apply_mem M_bar u_bar_star hi, col_submatrixCols] using
          hkkt.comp_slack ⟨i, hi⟩
      · simp [hi]
    · rw [← fisherMatrix_submatrixCols_eq_zeroExtend]; exact hkkt.stat_eq
  · exact fun hkkt_full ↦ (pricingViolation_eq_zero_iff X H_bar_star).mpr hkkt_full.quadForm_le

/-- Zero pricing violation characterizes global dual optimality `IsDualOptimal X H_bar_star`
whenever `(u_bar_star, H_bar_star)` is a KKT pair on `M_bar`. -/
theorem pricingViolation_eq_zero_iff_isDualOptimal {n : ℕ} {κ : Type*} [NeZero n]
    [Fintype κ] [DecidableEq κ] {X : Matrix (Fin n) κ ℝ} {M_bar : Finset κ}
    {u_bar_star : M_bar → ℝ} {H_bar_star : Matrix (Fin n) (Fin n) ℝ}
    (hkkt : IsKKTPair (submatrixCols (M_bar := M_bar) X) u_bar_star H_bar_star) :
    pricingViolation X H_bar_star = 0 ↔ IsDualOptimal X H_bar_star := by
  refine ⟨fun hz ↦ ?_, fun hopt ↦ (pricingViolation_eq_zero_iff X H_bar_star).mpr hopt.quadForm_le⟩
  have hkkt_full := (pricingViolation_eq_zero_iff_isKKTPair_zeroExtend hkkt).mp hz
  exact ((isKKTPair_iff_isPrimalOptimal_and_isDualOptimal X _ H_bar_star).mp hkkt_full).2

/-- **Strict Restricted-Objective Ascent**: if `(u₁, H₁)` is a KKT pair on `M₁`, `M₂` contains the
positive support `{i ∈ M₁ | 0 < u₁ i}` together with at least one violated column `j ∈ M₂`
(`0 < col X j ⬝ᵥ (H₁ *ᵥ col X j) - n`), and `(u₂, H₂)` is a KKT pair on `M₂`, then
`primalObj (submatrixCols (M_bar := M₁) X) u₁ < primalObj (submatrixCols (M_bar := M₂) X) u₂`. -/
theorem primalObj_lt_of_violated_mem {n : ℕ} {κ : Type*} [NeZero n] [DecidableEq κ]
    {X : Matrix (Fin n) κ ℝ} {M₁ M₂ : Finset κ}
    {u₁ : M₁ → ℝ} {H₁ : Matrix (Fin n) (Fin n) ℝ}
    {u₂ : M₂ → ℝ} {H₂ : Matrix (Fin n) (Fin n) ℝ}
    (hkkt₁ : IsKKTPair (submatrixCols (M_bar := M₁) X) u₁ H₁)
    (hsupp : ∀ i : M₁, 0 < u₁ i → i.1 ∈ M₂)
    {j : κ} (hj : j ∈ M₂) (hviol : 0 < col X j ⬝ᵥ (H₁ *ᵥ col X j) - (n : ℝ))
    (hkkt₂ : IsKKTPair (submatrixCols (M_bar := M₂) X) u₂ H₂) :
    primalObj (submatrixCols (M_bar := M₁) X) u₁ <
      primalObj (submatrixCols (M_bar := M₂) X) u₂ := by
  have h0 : ∀ i : M₁, i.1 ∉ M₂ → u₁ i = 0 := fun i hi ↦
    le_antisymm (not_lt.mp fun hpos ↦ hi (hsupp i hpos)) (hkkt₁.nonneg i)
  let u₁' : M₂ → ℝ := zeroExtendSub u₁
  have hu₁'_feas : IsPrimalFeasible u₁' := by
    refine (isPrimalFeasible_iff u₁').mpr ⟨?_, fun k ↦ ?_⟩
    · have hsum : ∑ k : M₂, u₁' k = ∑ i : M₁, u₁ i := by
        simpa only [smul_eq_mul, mul_one] using
          sum_smul_zeroExtendSub (M₂ := M₂) (u₁ := u₁) (fun _ ↦ (1 : ℝ)) h0
      rw [hsum]; exact hkkt₁.isPrimalFeasible.sum_eq_one
    · dsimp only [u₁']; rw [zeroExtendSub_apply]
      split_ifs with hk
      · exact hkkt₁.nonneg ⟨k.1, hk⟩
      · exact le_rfl
  have hM₁' : fisherMatrix (submatrixCols (M_bar := M₂) X) u₁' =
      fisherMatrix (submatrixCols (M_bar := M₁) X) u₁ := by
    rw [fisherMatrix_eq_sum_elemInfoMatrix, fisherMatrix_eq_sum_elemInfoMatrix]
    simp only [col_submatrixCols]
    exact sum_smul_zeroExtendSub (fun i ↦ ProbabilityTheory.elemInfoMatrix (col X i)) h0
  have hobj₁' : primalObj (submatrixCols (M_bar := M₂) X) u₁' =
      primalObj (submatrixCols (M_bar := M₁) X) u₁ := by
    rw [primalObj_def, primalObj_def, hM₁']
  have hpd₁' : (fisherMatrix (submatrixCols (M_bar := M₂) X) u₁').PosDef := by
    rw [hM₁']; exact hkkt₁.fisherMatrix_posDef
  obtain ⟨hu₂_opt, _⟩ :=
    (isKKTPair_iff_isPrimalOptimal_and_isDualOptimal
      (submatrixCols (M_bar := M₂) X) u₂ H₂).mp hkkt₂
  have hle : primalObj (submatrixCols (M_bar := M₁) X) u₁ ≤
      primalObj (submatrixCols (M_bar := M₂) X) u₂ := by
    rw [← hobj₁']; exact hu₂_opt.primalObj_le hu₁'_feas hpd₁'
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hu₁'_opt : IsPrimalOptimal (submatrixCols (M_bar := M₂) X) u₁' := by
    refine (isPrimalOptimal_iff (submatrixCols (M_bar := M₂) X) u₁').mpr
      ⟨hu₁'_feas, hpd₁', fun v hv hpdv ↦ ?_⟩
    rw [hobj₁', heq]; exact hu₂_opt.primalObj_le hv hpdv
  have hM_eq : fisherMatrix (submatrixCols (M_bar := M₂) X) u₁' =
      fisherMatrix (submatrixCols (M_bar := M₂) X) u₂ := hu₁'_opt.fisherMatrix_eq hu₂_opt
  have hH_eq : H₁ = H₂ := by
    rw [← hkkt₁.inv_fisherMatrix_eq, ← hkkt₂.inv_fisherMatrix_eq, hM₁'.symm, hM_eq]
  have hj_le : col X j ⬝ᵥ (H₂ *ᵥ col X j) ≤ (n : ℝ) := by
    simpa only [col_submatrixCols] using hkkt₂.quadForm_le ⟨j, hj⟩
  linarith [hH_eq ▸ hj_le]

end RestrictedMasterAndPricing

/-! ### 2. Harman–Pronzato Threshold, Support Elimination, and Ellipsoid Partition Geometry -/

section HarmanPronzato

theorem harmanPronzatoConst_def (n : ℕ) (ε : ℝ) :
    harmanPronzatoConst n ε =
      (n : ℝ) * (1 + ε / 2 - Real.sqrt (ε * (4 + ε - 4 / (n : ℝ))) / 2) :=
  ProbabilityTheory.harmanPronzatoConst_def n ε

theorem harmanPronzatoConst_zero (n : ℕ) : harmanPronzatoConst n 0 = (n : ℝ) :=
  ProbabilityTheory.harmanPronzatoConst_apply_zero n

theorem harmanPronzatoConst_one {ε : ℝ} (hε : 0 ≤ ε) : harmanPronzatoConst 1 ε = 1 :=
  ProbabilityTheory.harmanPronzatoConst_one hε

theorem harmanPronzatoConst_le_natCast (n : ℕ) [NeZero n] {ε : ℝ} (hε : 0 ≤ ε) :
    harmanPronzatoConst n ε ≤ (n : ℝ) :=
  ProbabilityTheory.harmanPronzatoConst_le_card hε

theorem harmanPronzatoConst_lt_natCast {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    harmanPronzatoConst n ε < (n : ℝ) :=
  ProbabilityTheory.harmanPronzatoConst_lt_card hn hε

theorem harmanPronzatoConst_pos (n : ℕ) [NeZero n] {ε : ℝ} (hε : 0 ≤ ε) :
    0 < harmanPronzatoConst n ε :=
  ProbabilityTheory.harmanPronzatoConst_pos hε

theorem meetsHPCondition_def {n : ℕ} {κ : Type*} [Fintype κ] (X : Matrix (Fin n) κ ℝ)
    (H : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    MeetsHPCondition X H v ↔ v ⬝ᵥ (H *ᵥ v) < harmanPronzatoConst n (pricingViolation X H) :=
  meetsHPCondition_iff X H v

/-- For any primal-feasible `u` with positive-definite Fisher matrix and `H = (fisherMatrix X u)⁻¹`,
the maximum violation `max_{i ∈ κ} (x_iᵀ H x_i - n)` is automatically nonnegative, so
`pricingViolation X H` coincides with the unguarded supremum over `Finset.univ`. -/
theorem exists_quadForm_ge_natCast_of_inv_fisherMatrix {n : ℕ} {κ : Type*}
    [Fintype κ] [DecidableEq κ] {X : Matrix (Fin n) κ ℝ} {u : κ → ℝ}
    (hu : IsPrimalFeasible u) (hM : (fisherMatrix X u).PosDef) :
    ∃ i : κ, (n : ℝ) ≤ col X i ⬝ᵥ ((fisherMatrix X u)⁻¹ *ᵥ col X i) := by
  have hM_ξ : (ProbabilityTheory.infoMatrix (col X) (toDiscreteDesign hu)).PosDef := by
    rwa [infoMatrix_toDiscreteDesign]
  obtain ⟨i, _, hi⟩ :=
    ProbabilityTheory.exists_quadForm_ge_card_of_inv_infoMatrix (col X) (toDiscreteDesign hu) hM_ξ
  rw [infoMatrix_toDiscreteDesign, Fintype.card_fin] at hi
  exact ⟨i, hi⟩

theorem pricingViolation_eq_sup'_sub {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {X : Matrix (Fin n) κ ℝ} {u : κ → ℝ} (hu : IsPrimalFeasible u)
    (hM : (fisherMatrix X u).PosDef) :
    ∃ hne : (Finset.univ : Finset κ).Nonempty,
      pricingViolation X (fisherMatrix X u)⁻¹ =
        Finset.univ.sup' hne
          (fun i ↦ col X i ⬝ᵥ ((fisherMatrix X u)⁻¹ *ᵥ col X i) - (n : ℝ)) := by
  obtain ⟨i₀, hi₀⟩ := exists_quadForm_ge_natCast_of_inv_fisherMatrix hu hM
  have hne : (Finset.univ : Finset κ).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  refine ⟨hne, le_antisymm ?_ ?_⟩
  · rw [pricingViolation_def, pricingViolationOn_le_iff]
    refine ⟨?_, fun i hi ↦ Finset.le_sup'
      (fun j ↦ col X j ⬝ᵥ ((fisherMatrix X u)⁻¹ *ᵥ col X j) - (n : ℝ)) hi⟩
    exact (sub_nonneg.mpr hi₀).trans
      (Finset.le_sup' (fun j ↦ col X j ⬝ᵥ ((fisherMatrix X u)⁻¹ *ᵥ col X j) - (n : ℝ))
        (Finset.mem_univ i₀))
  · exact Finset.sup'_le hne _ fun i _ ↦ sub_le_pricingViolation X (fisherMatrix X u)⁻¹ i

/-- **Harman–Pronzato Boundary Lower Bound**: if `u` is primal feasible with positive-definite
Fisher matrix, `H = (fisherMatrix X u)⁻¹`, and `(u_star, H_star)` is a KKT pair for `(MP)`–`(DMP)`,
then every vector `v ∈ ℝ^n` on the optimal ellipsoid boundary (`v ⬝ᵥ (H_star *ᵥ v) = n`) satisfies
`harmanPronzatoConst n (pricingViolation X H) ≤ v ⬝ᵥ (H *ᵥ v)`. -/
theorem quadForm_ge_harmanPronzatoConst_of_contact {n : ℕ} {κ : Type*} [NeZero n]
    [Fintype κ] [DecidableEq κ] {X : Matrix (Fin n) κ ℝ}
    {u u_star : κ → ℝ} {H H_star : Matrix (Fin n) (Fin n) ℝ}
    (hu : IsPrimalFeasible u) (hM : (fisherMatrix X u).PosDef)
    (hH : H = (fisherMatrix X u)⁻¹)
    (hkkt : IsKKTPair X u_star H_star)
    {v : Fin n → ℝ} (hv : v ⬝ᵥ (H_star *ᵥ v) = (n : ℝ)) :
    harmanPronzatoConst n (pricingViolation X H) ≤ v ⬝ᵥ (H *ᵥ v) := by
  have _ : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  have hM_ξ : (ProbabilityTheory.infoMatrix (col X) (toDiscreteDesign hu)).PosDef := by
    rwa [infoMatrix_toDiscreteDesign]
  have hu_star_opt : IsPrimalOptimal X u_star :=
    ((isKKTPair_iff_isPrimalOptimal_and_isDualOptimal X u_star H_star).mp hkkt).1
  have hopt_ξ := (isPrimalOptimal_iff_isLocallyDOptimal X hu_star_opt.isPrimalFeasible).mp
    hu_star_opt
  have hv_ξ : v ⬝ᵥ
      ((ProbabilityTheory.infoMatrix (col X)
        (toDiscreteDesign hu_star_opt.isPrimalFeasible))⁻¹ *ᵥ v) =
      (Fintype.card (Fin n) : ℝ) := by
    rw [infoMatrix_toDiscreteDesign, hkkt.inv_fisherMatrix_eq, Fintype.card_fin, hv]
  have hbound := ProbabilityTheory.quadForm_ge_harmanPronzatoConst_of_contact
    (col X) hM_ξ hopt_ξ hv_ξ
  rwa [Fintype.card_fin, infoMatrix_toDiscreteDesign, ← hH,
    ← pricingViolation_eq_dPricingViolation] at hbound

/-- **Harman–Pronzato Support Elimination Theorem**: if `u` is primal feasible with
`(fisherMatrix X u).PosDef`, `H = (fisherMatrix X u)⁻¹`, and `u_star` is primal optimal for `(MP)`,
then any candidate point `j` with `col X j ⬝ᵥ (H *ᵥ col X j) < harmanPronzatoConst n
(pricingViolation X H)` has zero weight `u_star j = 0`. -/
theorem eq_zero_of_isPrimalOptimal_of_lt_harmanPronzatoConst {n : ℕ} {κ : Type*} [NeZero n]
    [Fintype κ] [DecidableEq κ] {X : Matrix (Fin n) κ ℝ}
    {u u_star : κ → ℝ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hu : IsPrimalFeasible u) (hM : (fisherMatrix X u).PosDef)
    (hH : H = (fisherMatrix X u)⁻¹)
    (hu_star : IsPrimalOptimal X u_star)
    {j : κ} (hj : col X j ⬝ᵥ (H *ᵥ col X j) < harmanPronzatoConst n (pricingViolation X H)) :
    u_star j = 0 := by
  have _ : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  have hM_ξ : (ProbabilityTheory.infoMatrix (col X) (toDiscreteDesign hu)).PosDef := by
    rwa [infoMatrix_toDiscreteDesign]
  have hopt_ξ := (isPrimalOptimal_iff_isLocallyDOptimal X hu_star.isPrimalFeasible).mp hu_star
  rw [hH, ← infoMatrix_toDiscreteDesign X hu, pricingViolation_eq_dPricingViolation] at hj
  have h0 := ProbabilityTheory.eq_zero_of_isLocallyDOptimal_of_lt_harmanPronzatoConst
    (col X) hM_ξ hopt_ξ (by simpa only [Fintype.card_fin] using hj)
  rwa [toDiscreteDesign_apply] at h0

/-- Predicate form of Harman–Pronzato support elimination using `MeetsHPCondition`. -/
theorem eq_zero_of_isPrimalOptimal_of_meetsHPCondition {n : ℕ} {κ : Type*} [NeZero n]
    [Fintype κ] [DecidableEq κ] {X : Matrix (Fin n) κ ℝ}
    {u u_star : κ → ℝ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hu : IsPrimalFeasible u) (hM : (fisherMatrix X u).PosDef)
    (hH : H = (fisherMatrix X u)⁻¹)
    (hu_star : IsPrimalOptimal X u_star)
    {j : κ} (hj : MeetsHPCondition X H (col X j)) :
    u_star j = 0 :=
  eq_zero_of_isPrimalOptimal_of_lt_harmanPronzatoConst hu hM hH hu_star
    ((meetsHPCondition_iff X H (col X j)).mp hj)

/-- Points strictly outside the current ellipsoid `{v | vᵀ H v ≤ n}` strictly exceed the
Harman–Pronzato threshold `h_n(ε)` whenever `0 ≤ ε`. -/
theorem sub_harmanPronzatoConst_pos_of_sub_natCast_pos {n : ℕ} [NeZero n] {ε : ℝ} (hε : 0 ≤ ε)
    {H : Matrix (Fin n) (Fin n) ℝ} {v : Fin n → ℝ}
    (hv : 0 < v ⬝ᵥ (H *ᵥ v) - (n : ℝ)) :
    0 < v ⬝ᵥ (H *ᵥ v) - harmanPronzatoConst n ε := by
  linarith [harmanPronzatoConst_le_natCast n hε]

/-- Points satisfying the Harman–Pronzato inequality `vᵀ H v - h_n(ε) < 0` lie strictly in the
interior `{v | vᵀ H v - n < 0}` of the current ellipsoid whenever `0 ≤ ε`. -/
theorem sub_natCast_neg_of_sub_harmanPronzatoConst_neg {n : ℕ} [NeZero n] {ε : ℝ} (hε : 0 ≤ ε)
    {H : Matrix (Fin n) (Fin n) ℝ} {v : Fin n → ℝ}
    (hv : v ⬝ᵥ (H *ᵥ v) - harmanPronzatoConst n ε < 0) :
    v ⬝ᵥ (H *ᵥ v) - (n : ℝ) < 0 := by
  linarith [harmanPronzatoConst_le_natCast n hε]

/-- At `ε = 0`, the Harman–Pronzato inequality coincides with membership in the open ellipsoid
interior `{v | vᵀ H v < n}`. -/
theorem lt_harmanPronzatoConst_zero_iff {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    v ⬝ᵥ (H *ᵥ v) < harmanPronzatoConst n 0 ↔ v ⬝ᵥ (H *ᵥ v) < (n : ℝ) := by
  rw [harmanPronzatoConst_zero]

/-- Pairwise disjointness of the inner, annular, and exterior ellipsoid regions for `0 ≤ ε`. -/
theorem hpRegions_pairwise_disjoint {n : ℕ} [NeZero n] (H : Matrix (Fin n) (Fin n) ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    Disjoint (hpInnerRegion H ε) (hpAnnularRegion H ε) ∧
      Disjoint (hpInnerRegion H ε) (hpExteriorRegion H) ∧
      Disjoint (hpAnnularRegion H ε) (hpExteriorRegion H) := by
  have hle := harmanPronzatoConst_le_natCast n hε
  simp only [Set.disjoint_left, hpInnerRegion_def, hpAnnularRegion_def, hpExteriorRegion_def,
    Set.mem_ofPred_eq]
  exact ⟨fun _ h1 h2 ↦ not_le_of_gt h1 h2.1, fun _ h1 h2 ↦ by linarith,
    fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2⟩

/-- For `0 ≤ ε`, the inner, annular, and exterior ellipsoid regions cover all of `Fin n → ℝ`. -/
theorem hpRegions_union_eq_univ {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) :
    hpInnerRegion H ε ∪ hpAnnularRegion H ε ∪ hpExteriorRegion H = Set.univ := by
  ext v
  simp only [Set.mem_union, hpInnerRegion_def, hpAnnularRegion_def, hpExteriorRegion_def,
    Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  rcases lt_or_ge (v ⬝ᵥ (H *ᵥ v)) (harmanPronzatoConst n ε) with hlt | hge
  · exact Or.inl (Or.inl hlt)
  · exact (le_or_gt (v ⬝ᵥ (H *ᵥ v)) (n : ℝ)).elim (fun hle ↦ Or.inl (Or.inr ⟨hge, hle⟩)) Or.inr

end HarmanPronzato

end Papers.arxiv_2507_03210
