module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Sonnentag, "Finding the Smallest
   Possible Exact Aggregation of a Markov Chain", arXiv:2507.11157v1,
   https://arxiv.org/abs/2507.11157v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11157.MarkovAggregation
public import Papers.arxiv_2507_11157.GramSchmidtArnoldi

public import Mathlib.Data.Matrix.Block

/-!
# Arnoldi Aggregations, Minimality, and Nearly Completely Decomposable Bounds

Formalization of Chapter 3 (Sections 3.1–3.2, lines 750–996) of Patrick Sonnentag,
*"Finding the Smallest Possible Exact Aggregation of a Markov Chain"* (`arXiv:2507.11157v1`):

- **`k`-exact and Arnoldi aggregations (§3.1)**:
  - `IsKExact` (`def:k-exact-aggr`), monotonicity, and implication from `IsExact`.
  - `arnoldiAggregation` (`def:arnoldi-aggr`): `(rowArnoldiH, rowArnoldiQ, (‖p₀‖₂, 0, ..., 0))`,
    showing exact initial distribution matching `π₀ᵀ Q_j = p₀ᵀ` (`errorNorm₁ ... 0 = 0`) for
    `1 ≤ j`.
  - Lower-Hessenberg support shape of `π_k` (`prop:arnoldi-aggr-pik-form`) and exact remainder
    expansion (`prop:formula-arnoldi-aggr-error-basic`).
  - `(j - 1)`-exactness for size `j ≥ 1` (`lem:arnoldi-aggr-k0-exact`), exactness when `m ≥ |S|`
    (`lem:arnoldi-aggr-k0-geq-n-exact`), minimality among `(j - 1)`-exact and exact aggregations
    (`lem:k0-arnoldi-aggr-is-minimal`, `lem:k0-geq-n-arnoldi-aggr-is-minimal`), and main Theorems
    3.1.9 (`thrm:arnoldi-aggr-is-smallest-k-1-exact`) and 3.1.10
    (`thrm:arnoldi-aggr-is-smallest-exact`).
- **Nearly completely decomposable (NCD) Markov chains and error bound tightness (§3.2)**:
  - `IsNCDMatrix` (Definition 3.2.1, lines 926–942) via `Matrix.blockDiagonal'` and zero-row-sum
    perturbations.
  - Explicit `3 × 3` witness `ncdCounterexMatrix` proving Proposition 3.2.2
    (`prop:ncd-bound-counterex`: equality in Proposition 2.2.7 for every `ε ∈ (0, 1)` and every
    step `k : ℕ`).

## Main declarations

- `IsKExact`, `arnoldiAggregation`, `prop_arnoldi_aggr_pik_form`,
  `prop_arnoldi_aggr_pik_form_range`, `prop_formula_arnoldi_aggr_error_basic`.
- `lem_arnoldi_aggr_k0_exact`, `lem_arnoldi_aggr_k0_geq_n_exact`, `lem_k0_arnoldi_aggr_is_minimal`,
  `lem_k0_arnoldi_aggr_is_minimal_of_arnoldiSize`, `lem_k0_geq_n_arnoldi_aggr_is_minimal`,
  `thrm_arnoldi_aggr_is_smallest_k_1_exact`, `thrm_arnoldi_aggr_line11_is_smallest_m_exact`,
  `thrm_arnoldi_aggr_is_smallest_exact`, `thrm_arnoldi_aggr_is_smallest_exact_of_isProbDist`.
- `IsNCDMatrix`, `ncdCounterexMatrix`, `ncdCounterexInit`, `prop_ncd_bound_counterex`,
  `exampleChainFour_smallest_exact_witness`.

## Source correspondence

- `main.tex` (`arXiv:2507.11157v1`), §§3.1–3.2: `def:k-exact-aggr`,
  `def:arnoldi-aggr`, `prop:arnoldi-aggr-pik-form`, `prop:formula-arnoldi-aggr-error-basic`,
  `lem:arnoldi-aggr-k0-exact`, `lem:arnoldi-aggr-k0-geq-n-exact`, `lem:k0-arnoldi-aggr-is-minimal`,
  `lem:k0-geq-n-arnoldi-aggr-is-minimal`, `thrm:arnoldi-aggr-is-smallest-k-1-exact`,
  `thrm:arnoldi-aggr-is-smallest-exact`, `sec:aggregations-under-error-bounds`, and
  `prop:ncd-bound-counterex`.
-/

@[expose] public section

namespace Papers.arxiv_2507_11157

open Matrix PaperLib ProbabilityTheory
open scoped BigOperators

/-! ### 1. `k`-Exact Aggregations and Arnoldi Aggregation Construction (§3.1) -/

section KExactAndArnoldiAggr

/-- A state space aggregation is `k`-exact (initially exact up to step `k`) if `π₀ᵀ Π^i A = p₀ᵀ P^i`
for all `i ≤ k` (`def:k-exact-aggr`). -/
def IsKExact {S : Type*} [Fintype S] [DecidableEq S] {m : ℕ}
    (P : Matrix S S ℝ) (p₀ : S → ℝ) (agg : MarkovAggregation S m) (k : ℕ) : Prop :=
  ∀ i : ℕ, i ≤ k → approxTransDistr agg i = transientDistr p₀ P i

@[simp]
theorem isKExact_iff {S : Type*} [Fintype S] [DecidableEq S] {m : ℕ}
    (P : Matrix S S ℝ) (p₀ : S → ℝ) (agg : MarkovAggregation S m) (k : ℕ) :
    IsKExact P p₀ agg k ↔ ∀ i ≤ k, approxTransDistr agg i = transientDistr p₀ P i :=
  Iff.rfl

theorem isKExact_iff_vecMul {S : Type*} [Fintype S] [DecidableEq S] {m : ℕ}
    (P : Matrix S S ℝ) (p₀ : S → ℝ) (agg : MarkovAggregation S m) (k : ℕ) :
    IsKExact P p₀ agg k ↔
      ∀ i ≤ k, agg.initVec ᵥ* agg.stepMatrix ^ i ᵥ* agg.disaggMatrix = p₀ ᵥ* P ^ i := by
  simp [IsKExact, approxTransDistr_def, aggrTransDistr_def, transientDistr_def]

/-- Downward monotonicity of `k`-exactness in the step bound `k`. -/
theorem IsKExact.mono {S : Type*} [Fintype S] [DecidableEq S] {m : ℕ}
    {P : Matrix S S ℝ} {p₀ : S → ℝ} {agg : MarkovAggregation S m} {k k' : ℕ}
    (h : IsKExact P p₀ agg k) (hk : k' ≤ k) : IsKExact P p₀ agg k' :=
  fun i hi ↦ h i (hi.trans hk)

/-- Every exact aggregation is `k`-exact for all `k : ℕ`. -/
theorem IsExact.isKExact {S : Type*} [Fintype S] [DecidableEq S] {m : ℕ}
    {P : Matrix S S ℝ} {p₀ : S → ℝ} {agg : MarkovAggregation S m}
    (hex : IsExact P p₀ agg) (k : ℕ) : IsKExact P p₀ agg k :=
  fun i _ ↦ hex.approxTransDistr_eq i

/-- Every finite probability distribution is a nonzero vector and guarantees `Nonempty S`. -/
theorem isProbDist_ne_zero {S : Type*} [Fintype S] {p₀ : S → ℝ} (hp₀ : IsProbDist p₀) :
    p₀ ≠ 0 := by
  intro h0
  have h1 := hp₀.sum_eq_one
  simp [h0] at h1

private lemma vecMul_finset_sum {S T ι : Type*} [Fintype S] (s : Finset ι)
    (f : ι → S → ℝ) (M : Matrix S T ℝ) :
    (∑ i ∈ s, f i) ᵥ* M = ∑ i ∈ s, (f i ᵥ* M) :=
  map_sum M.vecMulLinear f s

/-- The Arnoldi aggregation of size `j` for transition matrix `P` and initial vector `p₀`
(`def:arnoldi-aggr`): `Π = H_j`, `A = Q_j`, and `π₀ = (‖p₀‖₂, 0, ..., 0)ᵀ`. -/
noncomputable def arnoldiAggregation {S : Type*} [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) (p₀ : S → ℝ) (j : ℕ) : MarkovAggregation S j where
  stepMatrix := rowArnoldiH p₀ P j
  disaggMatrix := rowArnoldiQ p₀ P j
  initVec := fun i ↦ if i.1 = 0 then ‖WithLp.toLp 2 p₀‖ else 0

@[simp]
theorem arnoldiAggregation_stepMatrix {S : Type*} [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) (p₀ : S → ℝ) (j : ℕ) :
    (arnoldiAggregation P p₀ j).stepMatrix = rowArnoldiH p₀ P j := rfl

@[simp]
theorem arnoldiAggregation_disaggMatrix {S : Type*} [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) (p₀ : S → ℝ) (j : ℕ) :
    (arnoldiAggregation P p₀ j).disaggMatrix = rowArnoldiQ p₀ P j := rfl

@[simp]
theorem arnoldiAggregation_initVec {S : Type*} [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) (p₀ : S → ℝ) (j : ℕ) (i : Fin j) :
    (arnoldiAggregation P p₀ j).initVec i = if i.1 = 0 then ‖WithLp.toLp 2 p₀‖ else 0 := rfl

/-- Initial Arnoldi projection identity `π₀ᵀ Q_j = p₀ᵀ` for `1 ≤ j`. -/
theorem arnoldiAggregation_initVec_vecMul_disaggMatrix {S : Type*} [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) (p₀ : S → ℝ) {j : ℕ} (hj : 1 ≤ j) :
    (arnoldiAggregation P p₀ j).initVec ᵥ* (arnoldiAggregation P p₀ j).disaggMatrix = p₀ := by
  ext s
  rw [Matrix.vecMul, dotProduct]
  have h0 : (⟨0, hj⟩ : Fin j) ∈ Finset.univ := Finset.mem_univ _
  rw [Finset.sum_eq_single (⟨0, hj⟩ : Fin j)]
  · simp only [arnoldiAggregation_initVec, arnoldiAggregation_disaggMatrix, rowArnoldiQ_apply,
      ↓reduceIte]
    exact congrFun (norm_smul_rowArnoldiVec_zero p₀ P) s
  · intro i _ hi
    have hi0 : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
    simp [hi0]
  · intro hm; exact absurd h0 hm

/-- Every nonempty Arnoldi aggregation (`1 ≤ j`) has zero initial transient error `‖e₀‖₁ = 0`. -/
@[simp]
theorem arnoldiAggregation_errorNorm_zero {S : Type*} [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) (p₀ : S → ℝ) {j : ℕ} (hj : 1 ≤ j) :
    errorNorm₁ P p₀ (arnoldiAggregation P p₀ j) 0 = 0 := by
  rw [errorNorm₁_def]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  rw [approxTransDistr_def, aggrTransDistr_zero,
    arnoldiAggregation_initVec_vecMul_disaggMatrix P p₀ hj, transientDistr_zero, sub_self, abs_zero]

/-- The `ℓ₁` norm of the Arnoldi initial vector `π₀ = (‖p₀‖₂, 0, ..., 0)` equals `‖p₀‖₂`. -/
theorem arnoldiAggregation_vecL1Norm_initVec {S : Type*} [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) (p₀ : S → ℝ) {j : ℕ} (hj : 1 ≤ j) :
    Matrix.vecL1Norm (arnoldiAggregation P p₀ j).initVec = ‖WithLp.toLp 2 p₀‖ := by
  rw [Matrix.vecL1Norm_def]
  have h0 : (⟨0, hj⟩ : Fin j) ∈ Finset.univ := Finset.mem_univ _
  rw [Finset.sum_eq_single (⟨0, hj⟩ : Fin j)]
  · simp [abs_of_nonneg (norm_nonneg _)]
  · intro i _ hi
    have hi0 : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
    simp [hi0]
  · intro hm; exact absurd h0 hm

end KExactAndArnoldiAggr

/-! ### 2. Structure of `π_k`, Error Remainder Formula, and Exactness (§3.1) -/

section ExactnessAndMinimality

/-- `prop:arnoldi-aggr-pik-form`: in an Arnoldi aggregation, all coordinates of `π_k` strictly after
index `k` vanish (`k < i → π_k i = 0`). -/
theorem prop_arnoldi_aggr_pik_form {S : Type*} [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) (p₀ : S → ℝ) (j k : ℕ) :
    ∀ i : Fin j, k < (i : ℕ) →
      aggrTransDistr (arnoldiAggregation P p₀ j) k i = 0 := by
  induction k with
  | zero =>
    intro i hi
    rw [aggrTransDistr_zero, arnoldiAggregation_initVec]
    simp [Nat.ne_of_gt hi]
  | succ k ih =>
    intro i hi
    rw [aggrTransDistr_succ, Matrix.vecMul, dotProduct, arnoldiAggregation_stepMatrix]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rcases le_or_gt (r : ℕ) k with hrk | hkr
    · have hlt : (r : ℕ) + 1 < (i : ℕ) := by omega
      rw [rowArnoldiH_apply_of_add_one_lt p₀ P hlt, mul_zero]
    · rw [ih r hkr, zero_mul]

/-- Exact coordinates view of `prop:arnoldi-aggr-pik-form` for `1 ≤ k ≤ j - 1`: there exists
`lam : Fin (k + 1) → ℝ` matching `π_k` on indices `≤ k` and vanishing above `k`. -/
theorem prop_arnoldi_aggr_pik_form_range {S : Type*} [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) (p₀ : S → ℝ) {j k : ℕ} (hk1 : 1 ≤ k) (hkj : k ≤ j - 1) :
    ∃ lam : Fin (k + 1) → ℝ, ∀ i : Fin j,
      aggrTransDistr (arnoldiAggregation P p₀ j) k i =
        if h : (i : ℕ) < k + 1 then lam ⟨i.1, h⟩ else 0 := by
  have hk_lt : k < j := by omega
  refine ⟨fun r ↦ aggrTransDistr (arnoldiAggregation P p₀ j) k ⟨r.1, r.2.trans_le hk_lt⟩,
    fun i ↦ ?_⟩
  split_ifs with hi
  · rfl
  · exact prop_arnoldi_aggr_pik_form P p₀ j k i (by omega)

/-- `prop:formula-arnoldi-aggr-error-basic`: recursive remainder representation of the `k`-step
approximated distribution `π₀ᵀ H_j^k Q_j` in terms of `rowArnoldiErr`. -/
theorem prop_formula_arnoldi_aggr_error_basic {S : Type*} [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) (p₀ : S → ℝ) (j k : ℕ) :
    let agg := arnoldiAggregation P p₀ j
    agg.initVec ᵥ* agg.stepMatrix ^ k ᵥ* agg.disaggMatrix =
      agg.initVec ᵥ* agg.disaggMatrix ᵥ* P ^ k -
        ∑ i ∈ Finset.range k,
          agg.initVec ᵥ* agg.stepMatrix ^ i ᵥ* rowArnoldiErr p₀ P j ᵥ* P ^ (k - 1 - i) := by
  dsimp only
  set agg := arnoldiAggregation P p₀ j
  induction k with
  | zero => simp
  | succ k ih =>
    have hrel : agg.stepMatrix * agg.disaggMatrix =
        agg.disaggMatrix * P - rowArnoldiErr p₀ P j := by
      simp only [agg, arnoldiAggregation_stepMatrix, arnoldiAggregation_disaggMatrix]
      exact eq_sub_of_add_eq (lem_arnoldi_relation p₀ P j)
    have hsplit : agg.initVec ᵥ* agg.stepMatrix ^ (k + 1) ᵥ* agg.disaggMatrix =
        (agg.initVec ᵥ* agg.stepMatrix ^ k ᵥ* agg.disaggMatrix) ᵥ* P -
          agg.initVec ᵥ* agg.stepMatrix ^ k ᵥ* rowArnoldiErr p₀ P j := by
      calc
        agg.initVec ᵥ* agg.stepMatrix ^ (k + 1) ᵥ* agg.disaggMatrix
            = (agg.initVec ᵥ* agg.stepMatrix ^ k) ᵥ* (agg.stepMatrix * agg.disaggMatrix) := by
              rw [pow_succ, ← Matrix.vecMul_vecMul, Matrix.vecMul_vecMul]
        _ = (agg.initVec ᵥ* agg.stepMatrix ^ k) ᵥ* (agg.disaggMatrix * P - rowArnoldiErr p₀ P j) :=
            by rw [hrel]
        _ = (agg.initVec ᵥ* agg.stepMatrix ^ k ᵥ* agg.disaggMatrix) ᵥ* P -
              agg.initVec ᵥ* agg.stepMatrix ^ k ᵥ* rowArnoldiErr p₀ P j := by
            rw [Matrix.vecMul_sub]
            simp only [Matrix.vecMul_vecMul, Matrix.mul_assoc]
    rw [hsplit, ih, Matrix.sub_vecMul, Matrix.vecMul_vecMul, ← pow_succ, vecMul_finset_sum]
    have hsum :
        ∑ i ∈ Finset.range k,
          (agg.initVec ᵥ* agg.stepMatrix ^ i ᵥ* rowArnoldiErr p₀ P j ᵥ* P ^ (k - 1 - i)) ᵥ* P =
          ∑ i ∈ Finset.range k,
            agg.initVec ᵥ* agg.stepMatrix ^ i ᵥ* rowArnoldiErr p₀ P j ᵥ* P ^ (k + 1 - 1 - i) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i < k := Finset.mem_range.mp hi
      have hexp : k - 1 - i + 1 = k + 1 - 1 - i := by omega
      rw [Matrix.vecMul_vecMul, ← pow_succ, hexp]
    rw [hsum, Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.vecMul_one]
    abel

/-- `lem:arnoldi-aggr-k0-exact`: an Arnoldi aggregation of dimension `j ≥ 1` is `(j - 1)`-exact. -/
theorem lem_arnoldi_aggr_k0_exact {S : Type*} [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) (p₀ : S → ℝ) {j : ℕ} (hj : 1 ≤ j) :
    IsKExact P p₀ (arnoldiAggregation P p₀ j) (j - 1) := by
  intro k hk
  rw [approxTransDistr_def, aggrTransDistr_def, prop_formula_arnoldi_aggr_error_basic]
  have hzero : ∀ i ∈ Finset.range k,
      (arnoldiAggregation P p₀ j).initVec ᵥ* (arnoldiAggregation P p₀ j).stepMatrix ^ i ᵥ*
        rowArnoldiErr p₀ P j = 0 := by
    intro i hi
    have hij : i < j - 1 := (Finset.mem_range.mp hi).trans_le hk
    ext s
    rw [Matrix.vecMul, dotProduct, Pi.zero_apply]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [rowArnoldiErr_apply]
    split_ifs with hr
    · have hir : i < (r : ℕ) := by omega
      have hpi := prop_arnoldi_aggr_pik_form P p₀ j i r hir
      rw [aggrTransDistr_def] at hpi
      rw [hpi, zero_mul]
    · rw [mul_zero]
  have hsum_zero :
      ∑ i ∈ Finset.range k,
        (arnoldiAggregation P p₀ j).initVec ᵥ* (arnoldiAggregation P p₀ j).stepMatrix ^ i ᵥ*
          rowArnoldiErr p₀ P j ᵥ* P ^ (k - 1 - i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by rw [hzero i hi, Matrix.zero_vecMul]
  rw [hsum_zero, sub_zero, arnoldiAggregation_initVec_vecMul_disaggMatrix P p₀ hj,
    transientDistr_def]

private lemma rowArnoldiSubdiag_zero_at_zero {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) : rowArnoldiSubdiag (0 : S → ℝ) M 0 = 0 := by
  rw [rowArnoldiSubdiag_def, Matrix.arnoldiSubdiag_def, Matrix.arnoldiRes_def]
  have h0 : WithLp.toLp 2 (0 : S → ℝ) = 0 := rfl
  have hq0 : Matrix.arnoldiVec Mᵀ (WithLp.toLp 2 (0 : S → ℝ)) 0 = 0 := by
    rw [Matrix.arnoldiVec_zero, h0, smul_zero]
  rw [hq0, map_zero, InnerProductSpace.mgsFinalRes_eq_sub_sum]
  simp

private lemma rowArnoldiVec_zero_init {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) : rowArnoldiVec (0 : S → ℝ) M 0 = 0 := by
  rw [rowArnoldiVec_zero, smul_zero]

/-- `lem:arnoldi-aggr-k0-geq-n-exact`: for a nonempty state space `S` and step bound `m ≥ |S|`,
the Arnoldi aggregation of size `j = arnoldiSize p₀ P m` is exact (`H_j Q_j = Q_j P` and
`π₀ᵀ Q_j = p₀ᵀ`). -/
theorem lem_arnoldi_aggr_k0_geq_n_exact {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (P : Matrix S S ℝ) (p₀ : S → ℝ) {m : ℕ} (hm : Fintype.card S ≤ m) :
    let j := arnoldiSize p₀ P m
    1 ≤ j ∧ j ≤ Fintype.card S ∧ IsExact P p₀ (arnoldiAggregation P p₀ j) := by
  dsimp only
  rcases eq_or_ne p₀ 0 with rfl | hp₀
  · have hpos : 0 < m := lt_of_lt_of_le Fintype.card_pos hm
    have hex : ∃ r < m, rowArnoldiSubdiag (0 : S → ℝ) P r = 0 :=
      ⟨0, hpos, rowArnoldiSubdiag_zero_at_zero P⟩
    have hj_eq : arnoldiSize (0 : S → ℝ) P m = 1 := by
      rw [arnoldiSize_eq_find_add_one hex]
      have hle : Nat.find hex = 0 := Nat.eq_zero_of_le_zero
        (Nat.find_min' hex ⟨hpos, rowArnoldiSubdiag_zero_at_zero P⟩)
      omega
    rw [hj_eq]
    have hQ0 : rowArnoldiQ (0 : S → ℝ) P 1 = 0 := by
      ext r s
      have hr : r = 0 := Subsingleton.elim r 0
      subst hr
      rw [rowArnoldiQ_apply, Fin.val_zero, rowArnoldiVec_zero_init]
      rfl
    refine ⟨le_rfl, Fintype.card_pos, ?_⟩
    rw [isExact_iff, arnoldiAggregation_initVec_vecMul_disaggMatrix P 0 le_rfl,
      arnoldiAggregation_stepMatrix, arnoldiAggregation_disaggMatrix, hQ0, Matrix.mul_zero,
      Matrix.zero_mul]
    exact ⟨rfl, rfl⟩
  · obtain ⟨hj1, hj_le, hrel⟩ := cor_arnoldi_iteration_ge_card hp₀ P hm
    refine ⟨hj1, hj_le, ?_⟩
    rw [isExact_iff, arnoldiAggregation_stepMatrix, arnoldiAggregation_disaggMatrix]
    exact ⟨hrel, by
      simpa only [arnoldiAggregation_disaggMatrix] using
        arnoldiAggregation_initVec_vecMul_disaggMatrix P p₀ hj1⟩

/-- `lem:k0-arnoldi-aggr-is-minimal` (prefix-nonbreakdown form): when `p₀ ≠ 0`, `1 ≤ j`, and no
prior Arnoldi subdiagonal vanishes (`∀ r + 1 < j, rowArnoldiSubdiag p₀ P r ≠ 0`), no
`(j - 1)`-exact aggregation has strictly fewer than `j` states. -/
theorem lem_k0_arnoldi_aggr_is_minimal {S : Type*} [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) {p₀ : S → ℝ} (hp₀ : p₀ ≠ 0) {j : ℕ} (hj : 1 ≤ j)
    (hsub : ∀ r : ℕ, r + 1 < j → rowArnoldiSubdiag p₀ P r ≠ 0) :
    IsKExact P p₀ (arnoldiAggregation P p₀ j) (j - 1) ∧
      ∀ {l : ℕ} (agg : MarkovAggregation S l), IsKExact P p₀ agg (j - 1) → j ≤ l := by
  refine ⟨lem_arnoldi_aggr_k0_exact P p₀ hj, fun {l} agg hagg ↦ ?_⟩
  let R : Submodule ℝ (S → ℝ) := Submodule.span ℝ (Set.range agg.disaggMatrix)
  have hmem_pow : ∀ k < j, p₀ ᵥ* P ^ k ∈ R := by
    intro k hk
    have hk' : k ≤ j - 1 := Nat.le_sub_one_of_lt hk
    have hEq := (isKExact_iff_vecMul P p₀ agg (j - 1)).mp hagg k hk'
    rw [← hEq, Matrix.vecMul_eq_sum]
    exact Submodule.sum_mem R fun r _ ↦ Submodule.smul_mem R _ (Submodule.subset_span ⟨r, rfl⟩)
  have hle_R : rowKrylovSubspace p₀ P j ≤ R := by
    rw [rowKrylovSubspace_eq_span, Submodule.span_le]
    rintro _ ⟨k, hk, rfl⟩
    exact hmem_pow k (Set.mem_Iio.mp hk)
  have hfin_K : Module.finrank ℝ (rowKrylovSubspace p₀ P j) = j :=
    finrank_rowKrylovSubspace_eq hp₀ P hj hsub
  have hfin_R : Module.finrank ℝ R ≤ l := by
    simpa [R, Set.finrank] using (finrank_range_le_card agg.disaggMatrix :
      Set.finrank ℝ (Set.range agg.disaggMatrix) ≤ Fintype.card (Fin l))
  exact (hfin_K ▸ Submodule.finrank_mono hle_R).trans hfin_R

/-- `lem:k0-arnoldi-aggr-is-minimal` for the automatic Arnoldi size `j = arnoldiSize p₀ P m`
(`1 ≤ m`): requires only `p₀ ≠ 0` (every intermediate subdiagonal is automatically nonzero). -/
theorem lem_k0_arnoldi_aggr_is_minimal_of_arnoldiSize {S : Type*} [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) {p₀ : S → ℝ} (hp₀ : p₀ ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    let j := arnoldiSize p₀ P m
    IsKExact P p₀ (arnoldiAggregation P p₀ j) (j - 1) ∧
      ∀ {l : ℕ} (agg : MarkovAggregation S l), IsKExact P p₀ agg (j - 1) → j ≤ l :=
  lem_k0_arnoldi_aggr_is_minimal P hp₀ (one_le_arnoldiSize p₀ P hm)
    (fun _ hr ↦ rowArnoldiSubdiag_ne_zero_of_lt_arnoldiSize p₀ P m hr)

/-- Probability-distribution specialization of `lem:k0-arnoldi-aggr-is-minimal_of_arnoldiSize`. -/
theorem lem_k0_arnoldi_aggr_is_minimal_of_isProbDist {S : Type*} [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) {p₀ : S → ℝ} (hp₀ : IsProbDist p₀) {m : ℕ} (hm : 1 ≤ m) :
    let j := arnoldiSize p₀ P m
    IsKExact P p₀ (arnoldiAggregation P p₀ j) (j - 1) ∧
      ∀ {l : ℕ} (agg : MarkovAggregation S l), IsKExact P p₀ agg (j - 1) → j ≤ l :=
  lem_k0_arnoldi_aggr_is_minimal_of_arnoldiSize P (isProbDist_ne_zero hp₀) hm

/-- `lem:k0-geq-n-arnoldi-aggr-is-minimal`: when `p₀ ≠ 0` and `m ≥ |S|`, no exact aggregation has
fewer states than `arnoldiSize p₀ P m`. -/
theorem lem_k0_geq_n_arnoldi_aggr_is_minimal {S : Type*} [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) {p₀ : S → ℝ} (hp₀ : p₀ ≠ 0) {m : ℕ} (hm : Fintype.card S ≤ m) :
    let j := arnoldiSize p₀ P m
    ∀ {l : ℕ} (agg : MarkovAggregation S l), IsExact P p₀ agg → j ≤ l := by
  dsimp only
  intro l agg hagg
  have hne : Nonempty S := by
    by_contra hemp
    exact hp₀ (funext fun s ↦ False.elim (hemp ⟨s⟩))
  have hm1 : 1 ≤ m := Nat.lt_of_lt_of_le Fintype.card_pos hm
  exact (lem_k0_arnoldi_aggr_is_minimal_of_arnoldiSize P hp₀ hm1).2 (l := l) agg
    (hagg.isKExact (arnoldiSize p₀ P m - 1))

/-- `thrm:arnoldi-aggr-is-smallest-k-1-exact`: when Algorithm `alg:arnoldi-iteration` with input
`m ≥ 1` returns at line 11 (`∀ r < m, rowArnoldiSubdiag p₀ P r ≠ 0`), `arnoldiSize p₀ P m = m` and
the `m`-state Arnoldi aggregation is `(m - 1)`-exact with minimal state space size. -/
theorem thrm_arnoldi_aggr_is_smallest_k_1_exact {S : Type*} [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) {p₀ : S → ℝ} (hp₀ : p₀ ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    (hsub : ∀ r : ℕ, r < m → rowArnoldiSubdiag p₀ P r ≠ 0) :
    arnoldiSize p₀ P m = m ∧
      IsKExact P p₀ (arnoldiAggregation P p₀ m) (m - 1) ∧
      ∀ {l : ℕ} (agg : MarkovAggregation S l), IsKExact P p₀ agg (m - 1) → m ≤ l := by
  have hno : ¬ ∃ r < m, rowArnoldiSubdiag p₀ P r = 0 := by
    rintro ⟨r, hr, hz⟩
    exact hsub r hr hz
  have hsize : arnoldiSize p₀ P m = m := arnoldiSize_eq_self hno
  have hmin := lem_k0_arnoldi_aggr_is_minimal P hp₀ hm
    (fun r hr ↦ hsub r (Nat.lt_of_succ_lt hr))
  exact ⟨hsize, hmin.1, hmin.2⟩

/-- Companion `(m + 1)`-state variant of `thrm:arnoldi-aggr-is-smallest-k-1-exact` matching
`cor:arnoldi-iter-line11-span` (when all `m` subdiagonals are nonzero, `q₀, ..., q_m` yield a
minimal `m`-exact aggregation of size `m + 1`). -/
theorem thrm_arnoldi_aggr_line11_is_smallest_m_exact {S : Type*} [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) {p₀ : S → ℝ} (hp₀ : p₀ ≠ 0) (m : ℕ)
    (hsub : ∀ r : ℕ, r < m → rowArnoldiSubdiag p₀ P r ≠ 0) :
    IsKExact P p₀ (arnoldiAggregation P p₀ (m + 1)) m ∧
      ∀ {l : ℕ} (agg : MarkovAggregation S l), IsKExact P p₀ agg m → m + 1 ≤ l :=
  lem_k0_arnoldi_aggr_is_minimal P hp₀ (Nat.succ_pos m)
    (fun r hr ↦ hsub r (Nat.lt_of_succ_lt_succ hr))

/-- `thrm:arnoldi-aggr-is-smallest-exact`: for `p₀ ≠ 0` and `m ≥ |S|`, the Arnoldi aggregation of
size `j = arnoldiSize p₀ P m` is exact and has the smallest possible state space size among all
exact aggregations. -/
theorem thrm_arnoldi_aggr_is_smallest_exact {S : Type*} [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) {p₀ : S → ℝ} (hp₀ : p₀ ≠ 0) {m : ℕ} (hm : Fintype.card S ≤ m) :
    let j := arnoldiSize p₀ P m
    1 ≤ j ∧ j ≤ Fintype.card S ∧ IsExact P p₀ (arnoldiAggregation P p₀ j) ∧
      ∀ {l : ℕ} (agg : MarkovAggregation S l), IsExact P p₀ agg → j ≤ l := by
  have hne : Nonempty S := by
    by_contra hemp
    exact hp₀ (funext fun s ↦ False.elim (hemp ⟨s⟩))
  obtain ⟨hj1, hj_le, hex⟩ := lem_arnoldi_aggr_k0_geq_n_exact P p₀ hm
  exact ⟨hj1, hj_le, hex, lem_k0_geq_n_arnoldi_aggr_is_minimal P hp₀ hm⟩

/-- `thrm:arnoldi-aggr-is-smallest-exact` for any Markov chain `(P, p₀)` with `IsProbDist p₀`. -/
theorem thrm_arnoldi_aggr_is_smallest_exact_of_isProbDist {S : Type*} [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) {p₀ : S → ℝ} (hp₀ : IsProbDist p₀)
    {m : ℕ} (hm : Fintype.card S ≤ m) :
    let j := arnoldiSize p₀ P m
    1 ≤ j ∧ j ≤ Fintype.card S ∧ IsExact P p₀ (arnoldiAggregation P p₀ j) ∧
      ∀ {l : ℕ} (agg : MarkovAggregation S l), IsExact P p₀ agg → j ≤ l :=
  thrm_arnoldi_aggr_is_smallest_exact P (isProbDist_ne_zero hp₀) hm

end ExactnessAndMinimality

/-! ### 3. Nearly Completely Decomposable Markov Chains and Bound Tightness (§3.2) -/

section NCDMarkovChains

/-- Definition of a nearly completely decomposable (NCD) Markov chain (`§3.2`, lines 926–942):
`P` is a stochastic matrix of the form `blockDiagonal'(P_1, ..., P_b) + ε • C` (up to state
reindexing `e`), where each `P_r` is stochastic, `0 < ε < 1`, every row sum of `C` is `0`,
off-diagonal entries of `C` lie in `{-1, 0, 1}`, and diagonal entries of `C` are integers. -/
def IsNCDMatrix {S : Type*} [Fintype S] (P : Matrix S S ℝ) : Prop :=
  IsStochasticMatrix P ∧
    ∃ (b : ℕ) (sz : Fin b → ℕ)
      (P_blk : ∀ r : Fin b, Matrix (Fin (sz r)) (Fin (sz r)) ℝ)
      (e : (Σ r : Fin b, Fin (sz r)) ≃ S)
      (C : Matrix S S ℝ) (ε : ℝ),
      (∀ r : Fin b, IsStochasticMatrix (P_blk r)) ∧
      0 < ε ∧ ε < 1 ∧
      (∀ i : S, ∑ j : S, C i j = 0) ∧
      (∀ i j : S, i ≠ j → C i j = -1 ∨ C i j = 0 ∨ C i j = 1) ∧
      (∀ i : S, ∃ z : ℤ, C i i = (z : ℝ)) ∧
      P = Matrix.reindex e e (Matrix.blockDiagonal' P_blk) + ε • C

theorem isNCDMatrix_def {S : Type*} [Fintype S] (P : Matrix S S ℝ) :
    IsNCDMatrix P ↔
      IsStochasticMatrix P ∧
        ∃ (b : ℕ) (sz : Fin b → ℕ)
          (P_blk : ∀ r : Fin b, Matrix (Fin (sz r)) (Fin (sz r)) ℝ)
          (e : (Σ r : Fin b, Fin (sz r)) ≃ S)
          (C : Matrix S S ℝ) (ε : ℝ),
          (∀ r : Fin b, IsStochasticMatrix (P_blk r)) ∧
          0 < ε ∧ ε < 1 ∧
          (∀ i : S, ∑ j : S, C i j = 0) ∧
          (∀ i j : S, i ≠ j → C i j = -1 ∨ C i j = 0 ∨ C i j = 1) ∧
          (∀ i : S, ∃ z : ℤ, C i i = (z : ℝ)) ∧
          P = Matrix.reindex e e (Matrix.blockDiagonal' P_blk) + ε • C :=
  Iff.rfl

/-- Explicit `3 × 3` NCD transition matrix `[[1 - ε, ε, 0], [0, 1, 0], [0, 1, 0]]` from the proof
of `prop:ncd-bound-counterex`. -/
noncomputable def ncdCounterexMatrix (ε : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![1 - ε, ε, 0],
      ![0, 1, 0],
      ![0, 1, 0]]

/-- Initial distribution `p₀ = (0, 0, 1)ᵀ` for `prop:ncd-bound-counterex`. -/
def ncdCounterexInit : Fin 3 → ℝ := ![0, 0, 1]

/-- The initial vector `ncdCounterexInit = (0, 0, 1)ᵀ` is a probability distribution. -/
theorem isProbDist_ncdCounterexInit : IsProbDist ncdCounterexInit := by
  rw [isProbDist_iff]
  refine ⟨fun i ↦ by fin_cases i <;> norm_num [ncdCounterexInit], ?_⟩
  simp [ncdCounterexInit, Fin.sum_univ_three]

/-- For every `ε ∈ (0, 1)`, `ncdCounterexMatrix ε` is a nearly completely decomposable stochastic
matrix (`IsNCDMatrix`). -/
theorem isNCDMatrix_ncdCounterexMatrix {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    IsNCDMatrix (ncdCounterexMatrix ε) := by
  have hstoch : IsStochasticMatrix (ncdCounterexMatrix ε) := by
    rw [isStochasticMatrix_iff]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [ncdCounterexMatrix] <;> linarith
    · fin_cases i <;> simp [ncdCounterexMatrix, Fin.sum_univ_three]
  let sz : Fin 2 → ℕ := ![1, 2]
  let P_blk : ∀ r : Fin 2, Matrix (Fin (sz r)) (Fin (sz r)) ℝ
    | ⟨0, _⟩ => Matrix.of fun _ _ ↦ (1 : ℝ)
    | ⟨1, _⟩ => Matrix.of fun _ j ↦ if (j : ℕ) = 0 then 1 else 0
  let toFin3 : (Σ r : Fin 2, Fin (sz r)) → Fin 3
    | ⟨⟨0, _⟩, _⟩ => 0
    | ⟨⟨1, _⟩, ⟨0, _⟩⟩ => 1
    | ⟨⟨1, _⟩, ⟨1, _⟩⟩ => 2
  let fromFin3 : Fin 3 → Σ r : Fin 2, Fin (sz r)
    | ⟨0, _⟩ => ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
    | ⟨1, _⟩ => ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩
    | ⟨2, _⟩ => ⟨⟨1, by decide⟩, ⟨1, by decide⟩⟩
  let e : (Σ r : Fin 2, Fin (sz r)) ≃ Fin 3 :=
    { toFun := toFin3
      invFun := fromFin3
      left_inv := fun ⟨r, k⟩ ↦ by
        fin_cases r <;> fin_cases k <;> rfl
      right_inv := fun i ↦ by
        fin_cases i <;> rfl }
  let C : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of
      ![![-1, 1, 0],
        ![0, 0, 0],
        ![0, 0, 0]]
  refine ⟨hstoch, 2, sz, P_blk, e, C, ε, fun r ↦ ?_, hε0, hε1, fun i ↦ ?_, fun i j hij ↦ ?_,
    fun i ↦ ?_, ?_⟩
  · fin_cases r
    · rw [isStochasticMatrix_iff]
      refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
      · simp [P_blk]
      · dsimp [P_blk]
        rw [Fintype.sum_eq_single ⟨0, by dsimp [sz]; decide⟩]
        intro y hy
        exfalso
        apply hy
        ext
        change (y : ℕ) = 0
        have hy1 : (y : ℕ) < 1 := y.2
        omega
    · rw [isStochasticMatrix_iff]
      refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
      · dsimp [P_blk]; split_ifs <;> norm_num
      · dsimp [P_blk]
        rw [Fintype.sum_eq_single ⟨0, by dsimp [sz]; decide⟩]
        · simp
        · intro y hy
          simp [show (y : ℕ) ≠ 0 from fun h ↦ hy (Fin.ext h)]
  · fin_cases i <;> simp [C, Fin.sum_univ_three]
  · fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    all_goals simp [C]
  · fin_cases i
    · exact ⟨-1, by simp [C]⟩
    · exact ⟨0, by simp [C]⟩
    · exact ⟨0, by simp [C]⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ncdCounterexMatrix, Matrix.reindex_apply, Matrix.submatrix_apply, e, fromFin3,
        Matrix.blockDiagonal'_apply, P_blk, C]; ring

private lemma rowArnoldiH_one_zero_zero {S : Type*} [Fintype S] [DecidableEq S]
    (x : S → ℝ) (M : Matrix S S ℝ) :
    rowArnoldiH x M 1 0 0 =
      inner ℝ (Matrix.arnoldiVec Mᵀ (WithLp.toLp 2 x) 0)
        (Mᵀ.toEuclideanLin (Matrix.arnoldiVec Mᵀ (WithLp.toLp 2 x) 0)) := by
  rw [rowArnoldiH_def, Matrix.transpose_apply, Matrix.arnoldiH_apply_diag,
    Matrix.arnoldiColCoeff_apply, InnerProductSpace.mgsCoeff_def]
  change inner ℝ _ (InnerProductSpace.mgsRes ℝ _ _ 0) = _
  rw [InnerProductSpace.mgsRes_zero]
  simp only [Fin.val_last, Fin.val_zero]

private lemma transientDistr_ncdCounterex (ε : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    transientDistr ncdCounterexInit (ncdCounterexMatrix ε) k = ![0, 1, 0] := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  induction m with
  | zero =>
    rw [transientDistr_succ, transientDistr_zero]
    ext i
    fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, ncdCounterexInit,
      ncdCounterexMatrix]
  | succ m ih =>
    rw [transientDistr_succ, ih (Nat.succ_pos m)]
    ext i
    fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, ncdCounterexMatrix]

/-- `prop:ncd-bound-counterex`: for every `ε ∈ (0, 1)`, the `3`-state NCD chain
`ncdCounterexMatrix ε` with `p₀ = (0, 0, 1)ᵀ` and `1`-state Arnoldi aggregation attains
`prop_general_error_bound` with exact equality for every step `k : ℕ`. -/
theorem prop_ncd_bound_counterex {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let P := ncdCounterexMatrix ε
    let p₀ := ncdCounterexInit
    let agg := arnoldiAggregation P p₀ 1
    IsNCDMatrix P ∧ IsProbDist p₀ ∧
      (∀ k : ℕ, errorNorm₁ P p₀ agg k =
        errorNorm₁ P p₀ agg 0 +
          Matrix.vecL1Norm agg.initVec *
            (open scoped Matrix.Norms.Operator in
              ‖agg.stepMatrix * agg.disaggMatrix - agg.disaggMatrix * P‖) *
            (let nStep := (open scoped Matrix.Norms.Operator in ‖agg.stepMatrix‖)
              if nStep ≠ 1 then (nStep ^ k - 1) / (nStep - 1) else (k : ℝ))) := by
  open scoped Matrix.Norms.Operator in
  dsimp only
  set P := ncdCounterexMatrix ε
  set p₀ := ncdCounterexInit
  set agg := arnoldiAggregation P p₀ 1
  have hncd : IsNCDMatrix P := isNCDMatrix_ncdCounterexMatrix hε0 hε1
  have hp₀ : IsProbDist p₀ := isProbDist_ncdCounterexInit
  have hp₀_norm : ‖WithLp.toLp 2 p₀‖ = 1 := by
    have hsq : ‖WithLp.toLp 2 p₀‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
      norm_num [p₀, ncdCounterexInit]
    nlinarith [norm_nonneg (WithLp.toLp 2 p₀)]
  have hq0_val : rowArnoldiVec p₀ P 0 = p₀ := by
    rw [rowArnoldiVec_zero, hp₀_norm, inv_one, one_smul]
  have hQ1 : agg.disaggMatrix = Matrix.of ![![0, 0, 1]] := by
    ext i j
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    rw [arnoldiAggregation_disaggMatrix, rowArnoldiQ_apply, Fin.val_zero, hq0_val]
    fin_cases j <;> simp [p₀, ncdCounterexInit]
  have hH1 : agg.stepMatrix = 0 := by
    ext i j
    have hi : i = 0 := Subsingleton.elim i 0
    have hj : j = 0 := Subsingleton.elim j 0
    subst hi hj
    rw [arnoldiAggregation_stepMatrix, rowArnoldiH_one_zero_zero, PiLp.inner_apply]
    simp [Fin.sum_univ_three, P, ncdCounterexMatrix, p₀, ncdCounterexInit]
  have hpi0_norm : Matrix.vecL1Norm agg.initVec = 1 := by
    rw [arnoldiAggregation_vecL1Norm_initVec P p₀ le_rfl, hp₀_norm]
  have hnH : ‖agg.stepMatrix‖ = 0 := by
    rw [hH1, norm_zero]
  have hD_norm :
      ‖agg.stepMatrix * agg.disaggMatrix - agg.disaggMatrix * P‖ = 1 := by
    have hD_eq : agg.stepMatrix * agg.disaggMatrix - agg.disaggMatrix * P =
        Matrix.of ![![0, -1, 0]] := by
      ext i j
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      rw [hH1, Matrix.zero_mul, zero_sub, hQ1]
      fin_cases j <;> simp [P, ncdCounterexMatrix]
    rw [hD_eq, Matrix.linfty_opNorm_def]
    have hsup : Finset.univ.sup (fun i : Fin 1 ↦
        ∑ j : Fin 3, ‖(Matrix.of ![![(0 : ℝ), -1, 0]] : Matrix (Fin 1) (Fin 3) ℝ) i j‖₊) =
        (1 : NNReal) := by
      have hu : (Finset.univ : Finset (Fin 1)) = {0} := Finset.univ_unique
      rw [hu, Finset.sup_singleton, Fin.sum_univ_three]
      simp
    rw [hsup, NNReal.coe_one]
  refine ⟨hncd, hp₀, fun k ↦ ?_⟩
  rw [arnoldiAggregation_errorNorm_zero P p₀ le_rfl, hpi0_norm, hD_norm, hnH, zero_add, one_mul]
  split_ifs with h
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [arnoldiAggregation_errorNorm_zero P p₀ le_rfl]
      norm_num
    · have he_k : errorNorm₁ P p₀ agg k = 1 := by
        have hk0 : k ≠ 0 := hk.ne'
        have hpow : agg.stepMatrix ^ k = 0 := by
          rw [hH1, zero_pow hk0]
        have happrox : approxTransDistr agg k = 0 := by
          rw [approxTransDistr_def, aggrTransDistr_def, hpow, Matrix.vecMul_zero,
            Matrix.zero_vecMul]
        rw [errorNorm₁_def, happrox, transientDistr_ncdCounterex ε hk, Fin.sum_univ_three]
        norm_num
      rw [he_k, zero_pow hk.ne']
      norm_num
  · exact absurd (by norm_num) h

/-- Non-vacuity witness instantiating `thrm_arnoldi_aggr_is_smallest_exact_of_isProbDist` on the
4-state Markov chain `exampleChainFour` (`fig:ex-markov-chain`) with `p₀ = (1, 0, 0, 0)`. -/
theorem exampleChainFour_smallest_exact_witness :
    let p₀ : Fin 4 → ℝ := ![1, 0, 0, 0]
    let j := arnoldiSize p₀ exampleChainFour 4
    IsStochasticMatrix exampleChainFour ∧ IsProbDist p₀ ∧ 1 ≤ j ∧ j ≤ 4 ∧
      IsExact exampleChainFour p₀ (arnoldiAggregation exampleChainFour p₀ j) ∧
      ∀ {l : ℕ} (agg : MarkovAggregation (Fin 4) l),
        IsExact exampleChainFour p₀ agg → j ≤ l := by
  dsimp only
  let p₀ : Fin 4 → ℝ := ![1, 0, 0, 0]
  have hp₀ : IsProbDist p₀ := by
    rw [isProbDist_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [p₀], ?_⟩
    simp [p₀, Fin.sum_univ_four]
  have hmain := thrm_arnoldi_aggr_is_smallest_exact_of_isProbDist exampleChainFour
    hp₀ (by norm_num : Fintype.card (Fin 4) ≤ 4)
  exact ⟨isStochasticMatrix_exampleChainFour, hp₀, hmain.1, by simpa using hmain.2.1,
    hmain.2.2.1, hmain.2.2.2⟩

end NCDMarkovChains

end Papers.arxiv_2507_11157
