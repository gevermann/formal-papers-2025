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
# Support-Restricted KKT Invariance and Multi-Subset Exchange Local Search

This module formalizes, under standard Lean axioms, Sections 4 and 4.1 (plus Algorithm 4 in
Section 5.3) of Ahipasaoglu, Cipolla, and Gondzio (`arXiv:2507.03210`):

1. **Support restriction identity and primal-dual invariance**:
   Full row rank `n` of `X.submatrix id Subtype.val` on `primalSupport u_star`, restriction of
   any KKT pair `(u_star, H_star)` to `primalSupport u_star`, equality of optimal values on the
   full candidate set and on the positive support, and invariance of `primalObj X u` and
   `(fisherMatrix X u)⁻¹` across all primal-optimal solutions of `(MP)`.
2. **Multi-subset Gram matrices, initialization, and exchange local search**:
   Algebraic and spectral properties of `gramMultiset`, normalized count weights `multisetWeights`,
   automatic cardinality bound `n ≤ I.card` when `(gramMultiset X I).det ≠ 0`, existence of a valid
   size-`N` initial multiset `I₀` on `primalSupport u_star` (`exists_validLocalSearchInit_of_kkt`),
   and well-founded terminating definitions and invariants of greedy `localSearch` and
   best-improvement `bestLocalSearch`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2507_03210

/-! ### 1. Positive Support Restriction and Primal-Dual Invariance -/

section SupportRestriction

theorem zeroExtend_restrict_eq_of_support_subset {κ : Type*} [Fintype κ] [DecidableEq κ]
    {u : κ → ℝ} {S : Finset κ} (hu : ∀ i : κ, 0 ≤ u i) (hS : primalSupport u ⊆ S) :
    zeroExtend S (fun i : S ↦ u i.1) = u := by
  ext i
  by_cases hi : i ∈ S
  · exact zeroExtend_apply_mem S (fun j : S ↦ u j.1) hi
  · rw [zeroExtend_apply_notMem S (fun j : S ↦ u j.1) hi]
    by_contra hne
    exact hi (hS (mem_primalSupport_iff.mpr (lt_of_le_of_ne (hu i) hne)))

theorem fisherMatrix_submatrix_restrict {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X : Matrix (Fin n) κ ℝ) {u : κ → ℝ} {S : Finset κ}
    (hu : ∀ i : κ, 0 ≤ u i) (hS : primalSupport u ⊆ S) :
    fisherMatrix (X.submatrix id Subtype.val) (fun i : S ↦ u i.1) = fisherMatrix X u := by
  rw [← fisherMatrix_zeroExtend, zeroExtend_restrict_eq_of_support_subset hu hS]

theorem primalObj_submatrix_restrict {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X : Matrix (Fin n) κ ℝ) {u : κ → ℝ} {S : Finset κ}
    (hu : ∀ i : κ, 0 ≤ u i) (hS : primalSupport u ⊆ S) :
    primalObj (X.submatrix id Subtype.val) (fun i : S ↦ u i.1) = primalObj X u := by
  rw [← primalObj_zeroExtend, zeroExtend_restrict_eq_of_support_subset hu hS]

theorem isPrimalFeasible_restrict_of_support_subset {κ : Type*} [Fintype κ]
    {u : κ → ℝ} {S : Finset κ} (hu : IsPrimalFeasible u) (hS : primalSupport u ⊆ S) :
    IsPrimalFeasible (fun i : S ↦ u i.1) := by
  classical
  rwa [← isPrimalFeasible_zeroExtend_iff S, zeroExtend_restrict_eq_of_support_subset hu.nonneg hS]

/-- If `(u_star, H_star)` is a KKT pair, the submatrix of `X` restricted to any subset `S`
containing `primalSupport u_star` has full row rank `n`. -/
theorem IsKKTPair.rank_submatrix_of_support_subset {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {X : Matrix (Fin n) κ ℝ} {u_star : κ → ℝ} {H_star : Matrix (Fin n) (Fin n) ℝ}
    (h : IsKKTPair X u_star H_star) {S : Finset κ} (hS : primalSupport u_star ⊆ S) :
    (X.submatrix id ((↑) : S → κ)).rank = n := by
  refine fisherMatrix_posDef_imp_rank_eq (u := fun i : S ↦ u_star i.1)
    (fun i ↦ h.nonneg i.1) ?_
  rw [fisherMatrix_submatrix_restrict X h.nonneg hS]
  exact h.fisherMatrix_posDef

/-- Full row rank `n` of the support-restricted candidate matrix `X_S` for any KKT pair
`(u_star, H_star)`. -/
theorem IsKKTPair.rank_submatrix_primalSupport {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {X : Matrix (Fin n) κ ℝ} {u_star : κ → ℝ} {H_star : Matrix (Fin n) (Fin n) ℝ}
    (h : IsKKTPair X u_star H_star) :
    (X.submatrix id ((↑) : primalSupport u_star → κ)).rank = n :=
  h.rank_submatrix_of_support_subset Finset.Subset.rfl

/-- Restriction of a KKT pair `(u_star, H_star)` to any subset `S` containing
`primalSupport u_star` remains a KKT pair on `X.submatrix id Subtype.val`. -/
theorem IsKKTPair.restrict_of_support_subset {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {X : Matrix (Fin n) κ ℝ} {u_star : κ → ℝ} {H_star : Matrix (Fin n) (Fin n) ℝ}
    (h : IsKKTPair X u_star H_star) {S : Finset κ} (hS : primalSupport u_star ⊆ S) :
    IsKKTPair (X.submatrix id ((↑) : S → κ)) (fun i : S ↦ u_star i.1) H_star := by
  rw [isKKTPair_iff]
  refine ⟨h.posDef, fun i ↦ ?_, fun i ↦ h.nonneg i.1, fun i ↦ ?_, ?_⟩
  · simpa only [col_submatrix_subtype] using h.quadForm_le i.1
  · simpa only [col_submatrix_subtype] using h.comp_slack i.1
  · rw [fisherMatrix_submatrix_restrict X h.nonneg hS]; exact h.stat_eq

/-- Restriction of a KKT pair `(u_star, H_star)` to `primalSupport u_star` is a KKT pair on the
support-restricted candidate matrix. -/
theorem IsKKTPair.restrict_primalSupport {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {X : Matrix (Fin n) κ ℝ} {u_star : κ → ℝ} {H_star : Matrix (Fin n) (Fin n) ℝ}
    (h : IsKKTPair X u_star H_star) :
    IsKKTPair (X.submatrix id ((↑) : primalSupport u_star → κ))
      (fun i : primalSupport u_star ↦ u_star i.1) H_star :=
  h.restrict_of_support_subset Finset.Subset.rfl

/-- For `n ≥ 1` and `IsKKTPair X u_star H_star`, restricting `u_star` to `primalSupport u_star`
yields a primal-optimal solution of the support-restricted limit problem. -/
theorem IsKKTPair.isPrimalOptimal_submatrix_primalSupport {n : ℕ} {κ : Type*} [NeZero n]
    [Fintype κ] [DecidableEq κ] {X : Matrix (Fin n) κ ℝ} {u_star : κ → ℝ}
    {H_star : Matrix (Fin n) (Fin n) ℝ} (h : IsKKTPair X u_star H_star) :
    IsPrimalOptimal (X.submatrix id ((↑) : primalSupport u_star → κ))
      (fun i : primalSupport u_star ↦ u_star i.1) :=
  ((isKKTPair_iff_isPrimalOptimal_and_isDualOptimal _ _ _).mp h.restrict_primalSupport).1

/-- For `n ≥ 1` and `IsKKTPair X u_star H_star`, `H_star` remains dual optimal for the
support-restricted MVEE problem on `primalSupport u_star`. -/
theorem IsKKTPair.isDualOptimal_submatrix_primalSupport {n : ℕ} {κ : Type*} [NeZero n]
    [Fintype κ] [DecidableEq κ] {X : Matrix (Fin n) κ ℝ} {u_star : κ → ℝ}
    {H_star : Matrix (Fin n) (Fin n) ℝ} (h : IsKKTPair X u_star H_star) :
    IsDualOptimal (X.submatrix id ((↑) : primalSupport u_star → κ)) H_star :=
  ((isKKTPair_iff_isPrimalOptimal_and_isDualOptimal _ _ _).mp h.restrict_primalSupport).2

/-- Support-restricted strong duality identity: for `n ≥ 1` and `IsKKTPair X u_star H_star`,
the primal objective on `primalSupport u_star`, the dual objective at `H_star`, and the full
primal objective at `u_star` all coincide. -/
theorem primalObj_submatrix_primalSupport_eq_dualObj {n : ℕ} {κ : Type*} [NeZero n]
    [Fintype κ] [DecidableEq κ] {X : Matrix (Fin n) κ ℝ} {u_star : κ → ℝ}
    {H_star : Matrix (Fin n) (Fin n) ℝ} (h : IsKKTPair X u_star H_star) :
    primalObj (X.submatrix id ((↑) : primalSupport u_star → κ))
        (fun i : primalSupport u_star ↦ u_star i.1) = dualObj H_star ∧
      dualObj H_star = primalObj X u_star := by
  have hfull : primalObj X u_star = dualObj H_star :=
    (primalObj_eq_dualObj_iff_isKKTPair h.isPrimalFeasible h.fisherMatrix_posDef
      h.isDualFeasible).mpr h
  exact ⟨(primalObj_submatrix_restrict X h.nonneg Finset.Subset.rfl).trans hfull, hfull.symm⟩

/-- Any two primal-optimal solutions of `(MP)` attain the exact same optimal objective value
`ϕ_Rel = primalObj X u`. -/
theorem IsPrimalOptimal.primalObj_eq {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {X : Matrix (Fin n) κ ℝ} {u₁ u₂ : κ → ℝ}
    (h₁ : IsPrimalOptimal X u₁) (h₂ : IsPrimalOptimal X u₂) :
    primalObj X u₁ = primalObj X u₂ := by
  rw [primalObj_def, primalObj_def, h₁.fisherMatrix_eq h₂]

/-- Any two primal-optimal solutions of `(MP)` induce the exact same inverse Fisher matrix
`(fisherMatrix X u)⁻¹ = H_star`. -/
theorem IsPrimalOptimal.inv_fisherMatrix_eq {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {X : Matrix (Fin n) κ ℝ} {u₁ u₂ : κ → ℝ}
    (h₁ : IsPrimalOptimal X u₁) (h₂ : IsPrimalOptimal X u₂) :
    (fisherMatrix X u₁)⁻¹ = (fisherMatrix X u₂)⁻¹ :=
  congrArg Inv.inv (h₁.fisherMatrix_eq h₂)

/-- Weak duality across support restriction: if `u_star` is primal feasible with positive-definite
Fisher matrix, `primalSupport u_star ⊆ S`, and `H` is dual feasible on `X_S`, then
`primalObj X u_star ≤ dualObj H`. -/
theorem primalObj_le_dualObj_of_support_subset {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {X : Matrix (Fin n) κ ℝ} {u_star : κ → ℝ} {S : Finset κ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hu : IsPrimalFeasible u_star) (hM : (fisherMatrix X u_star).PosDef)
    (hS : primalSupport u_star ⊆ S)
    (hH : IsDualFeasible (X.submatrix id ((↑) : S → κ)) H) :
    primalObj X u_star ≤ dualObj H := by
  rw [← primalObj_submatrix_restrict X hu.nonneg hS]
  refine primalObj_le_dualObj (isPrimalFeasible_restrict_of_support_subset hu hS) ?_ hH
  rwa [fisherMatrix_submatrix_restrict X hu.nonneg hS]

end SupportRestriction

/-! ### 2. Multi-Subset Designs and Exchange Local Search Algorithms -/

section MultiSubsetAndLocalSearch

@[simp] theorem gramMultiset_zero {n : ℕ} {κ : Type*} (X : Matrix (Fin n) κ ℝ) :
    gramMultiset X 0 = 0 := by simp [gramMultiset_def]

@[simp] theorem gramMultiset_cons {n : ℕ} {κ : Type*} (X : Matrix (Fin n) κ ℝ) (i : κ)
    (I : Multiset κ) :
    gramMultiset X (i ::ₘ I) =
      ProbabilityTheory.elemInfoMatrix (col X i) + gramMultiset X I := by
  simp [gramMultiset_def]

@[simp] theorem gramMultiset_singleton {n : ℕ} {κ : Type*} (X : Matrix (Fin n) κ ℝ) (i : κ) :
    gramMultiset X {i} = ProbabilityTheory.elemInfoMatrix (col X i) := by
  simp [gramMultiset_def]

theorem gramMultiset_add {n : ℕ} {κ : Type*} (X : Matrix (Fin n) κ ℝ) (I₁ I₂ : Multiset κ) :
    gramMultiset X (I₁ + I₂) = gramMultiset X I₁ + gramMultiset X I₂ := by
  simp [gramMultiset_def]

/-- Single-exchange update formula for `gramMultiset`: replacing `i ∈ I` by `j` subtracts
`x_i x_iᵀ` and adds `x_j x_jᵀ`. -/
theorem gramMultiset_erase_cons {n : ℕ} {κ : Type*} [DecidableEq κ] (X : Matrix (Fin n) κ ℝ)
    {I : Multiset κ} {i : κ} (hi : i ∈ I) (j : κ) :
    gramMultiset X (j ::ₘ I.erase i) =
      gramMultiset X I - ProbabilityTheory.elemInfoMatrix (col X i) +
        ProbabilityTheory.elemInfoMatrix (col X j) := by
  have hG : gramMultiset X I =
      ProbabilityTheory.elemInfoMatrix (col X i) + gramMultiset X (I.erase i) := by
    conv_lhs => rw [← Multiset.cons_erase hi]
    exact gramMultiset_cons X i (I.erase i)
  rw [gramMultiset_cons, hG]; abel

theorem gramMultiset_transpose {n : ℕ} {κ : Type*} (X : Matrix (Fin n) κ ℝ) (I : Multiset κ) :
    (gramMultiset X I)ᵀ = gramMultiset X I := by
  refine Multiset.induction_on I (by simp) fun i J ih ↦ ?_
  rw [gramMultiset_cons, Matrix.transpose_add, ProbabilityTheory.elemInfoMatrix_transpose, ih]

theorem gramMultiset_isHermitian {n : ℕ} {κ : Type*} (X : Matrix (Fin n) κ ℝ) (I : Multiset κ) :
    (gramMultiset X I).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact gramMultiset_transpose X I

theorem gramMultiset_posSemidef {n : ℕ} {κ : Type*} (X : Matrix (Fin n) κ ℝ) (I : Multiset κ) :
    (gramMultiset X I).PosSemidef := by
  refine Multiset.induction_on I ?_ fun i J ih ↦ ?_
  · rw [gramMultiset_zero]; exact Matrix.PosSemidef.zero
  · rw [gramMultiset_cons]; exact (ProbabilityTheory.elemInfoMatrix_posSemidef (col X i)).add ih

theorem gramMultiset_posDef_iff_det_ne_zero {n : ℕ} {κ : Type*} (X : Matrix (Fin n) κ ℝ)
    (I : Multiset κ) :
    (gramMultiset X I).PosDef ↔ (gramMultiset X I).det ≠ 0 :=
  (gramMultiset_posSemidef X I).posDef_iff_det_ne_zero

theorem trace_mul_gramMultiset {n : ℕ} {κ : Type*} (A : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) κ ℝ) (I : Multiset κ) :
    (A * gramMultiset X I).trace = (I.map fun i ↦ col X i ⬝ᵥ (A *ᵥ col X i)).sum := by
  refine Multiset.induction_on I (by simp) fun i J ih ↦ ?_
  rw [gramMultiset_cons, Matrix.mul_add, Matrix.trace_add,
    ProbabilityTheory.trace_mul_elemInfoMatrix, ih, Multiset.map_cons, Multiset.sum_cons]

theorem gramMultiset_eq_sum_count {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X : Matrix (Fin n) κ ℝ) (I : Multiset κ) :
    gramMultiset X I =
      ∑ i : κ, (I.count i : ℝ) • ProbabilityTheory.elemInfoMatrix (col X i) := by
  refine Multiset.induction_on I (by simp) fun j J ih ↦ ?_
  rw [gramMultiset_cons, ih]
  symm
  calc ∑ i : κ, ((j ::ₘ J).count i : ℝ) • ProbabilityTheory.elemInfoMatrix (col X i)
      = ∑ i : κ, ((if i = j then (1 : ℝ) else 0) + (J.count i : ℝ)) •
          ProbabilityTheory.elemInfoMatrix (col X i) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [Multiset.count_cons]; split_ifs <;> simp [Nat.cast_add, add_comm]
    _ = ProbabilityTheory.elemInfoMatrix (col X j) +
          ∑ i : κ, (J.count i : ℝ) • ProbabilityTheory.elemInfoMatrix (col X i) := by
        simp [add_smul, Finset.sum_add_distrib]

private lemma sum_count_univ {κ : Type*} [Fintype κ] [DecidableEq κ] (I : Multiset κ) :
    (∑ i : κ, I.count i) = I.card := by
  refine Multiset.induction_on I (by simp) fun j J ih ↦ ?_
  simp only [Multiset.count_cons, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, ih, Multiset.card_cons]

/-- When `0 < N` and `I.card = N`, `multisetWeights N I` is feasible for the exact experimental
design problem `(ED)` of size `N`. -/
theorem isExactFeasible_multisetWeights {κ : Type*} [Fintype κ] [DecidableEq κ] {N : ℕ}
    (hN : 0 < N) {I : Multiset κ} (hcard : I.card = N) :
    IsExactFeasible N (multisetWeights N I) := by
  rw [multisetWeights_def]
  exact isExactFeasible_of_counts hN ((sum_count_univ I).trans hcard)

/-- The normalized Fisher matrix of `multisetWeights N I` equals `(1 / N) • gramMultiset X I`. -/
theorem fisherMatrix_multisetWeights {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X : Matrix (Fin n) κ ℝ) (N : ℕ) (I : Multiset κ) :
    fisherMatrix X (multisetWeights N I) = (1 / (N : ℝ)) • gramMultiset X I := by
  rw [fisherMatrix_eq_sum_elemInfoMatrix, gramMultiset_eq_sum_count, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [multisetWeights_apply, smul_smul, div_eq_mul_inv, one_div, mul_comm]

/-- Inverse-scalar variant of `fisherMatrix_multisetWeights`. -/
theorem fisherMatrix_multisetWeights_inv {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X : Matrix (Fin n) κ ℝ) (N : ℕ) (I : Multiset κ) :
    fisherMatrix X (multisetWeights N I) = (N : ℝ)⁻¹ • gramMultiset X I := by
  simpa only [one_div] using fisherMatrix_multisetWeights X N I

/-- Exact matrix identity `X * (N • diagonal (multisetWeights N I)) * Xᵀ = gramMultiset X I`
for `0 < N`. -/
theorem mul_smul_diagonal_multisetWeights_mul_transpose {n : ℕ} {κ : Type*} [Fintype κ]
    [DecidableEq κ] (X : Matrix (Fin n) κ ℝ) {N : ℕ} (hN : 0 < N) (I : Multiset κ) :
    X * ((N : ℝ) • Matrix.diagonal (multisetWeights N I)) * Xᵀ = gramMultiset X I := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [Matrix.mul_smul, Matrix.smul_mul, ← fisherMatrix_def,
    fisherMatrix_multisetWeights_inv X N I, smul_smul, mul_inv_cancel₀ hN0, one_smul]

/-- **Automatic cardinality bound**: if `gramMultiset X I` is nonsingular, then `n ≤ I.card`. -/
theorem le_card_of_gramMultiset_det_ne_zero {n : ℕ} {κ : Type*}
    {X : Matrix (Fin n) κ ℝ} {I : Multiset κ} (hdet : (gramMultiset X I).det ≠ 0) :
    n ≤ I.card := by
  classical
  have hrange : LinearMap.range (gramMultiset X I).mulVecLin ≤
      Submodule.span ℝ (col X '' (I.toFinset : Set κ)) := by
    rintro _ ⟨v, rfl⟩
    change gramMultiset X I *ᵥ v ∈ Submodule.span ℝ (col X '' (I.toFinset : Set κ))
    suffices ∀ J : Multiset κ, J ⊆ I →
        gramMultiset X J *ᵥ v ∈ Submodule.span ℝ (col X '' (I.toFinset : Set κ)) from
      this I (Multiset.Subset.refl I)
    intro J
    refine Multiset.induction_on J (fun _ ↦ by simp) fun i K ih hsub ↦ ?_
    rw [gramMultiset_cons, Matrix.add_mulVec, ProbabilityTheory.elemInfoMatrix_mulVec]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨i, Multiset.mem_toFinset.mpr (hsub (Multiset.mem_cons_self i K)), rfl⟩))
      (ih fun x hx ↦ hsub (Multiset.mem_cons_of_mem hx))
  have hsurj : Function.Surjective (gramMultiset X I).mulVecLin := fun y ↦
    ⟨(gramMultiset X I)⁻¹ *ᵥ y, by
      change gramMultiset X I *ᵥ ((gramMultiset X I)⁻¹ *ᵥ y) = y
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
        Matrix.one_mulVec]⟩
  have hspan_top : Submodule.span ℝ (col X '' (I.toFinset : Set κ)) = ⊤ :=
    top_unique ((LinearMap.range_eq_top.mpr hsurj) ▸ hrange)
  calc n = Module.finrank ℝ (⊤ : Submodule ℝ (Fin n → ℝ)) := by simp
    _ = Module.finrank ℝ (Submodule.span ℝ ((I.toFinset.image (col X) : Finset (Fin n → ℝ)) :
          Set (Fin n → ℝ))) := by rw [Finset.coe_image, hspan_top]
    _ ≤ (I.toFinset.image (col X)).card := finrank_span_finset_le_card _
    _ ≤ I.toFinset.card := Finset.card_image_le
    _ ≤ I.card := Multiset.toFinset_card_le I

theorem isLocalSearchValidInput_def {n : ℕ} {κ : Type*} (X : Matrix (Fin n) κ ℝ) (S : Finset κ)
    (N : ℕ) (I : Multiset κ) :
    IsLocalSearchValidInput X S N I ↔
      I.card = N ∧ (∀ i ∈ I, i ∈ S) ∧ (gramMultiset X I).det ≠ 0 :=
  isLocalSearchValidInput_iff X S N I

theorem IsLocalSearchValidInput.card_eq {n : ℕ} {κ : Type*} {X : Matrix (Fin n) κ ℝ}
    {S : Finset κ} {N : ℕ} {I : Multiset κ} (h : IsLocalSearchValidInput X S N I) :
    I.card = N := ((isLocalSearchValidInput_iff X S N I).mp h).1

theorem IsLocalSearchValidInput.mem_support {n : ℕ} {κ : Type*} {X : Matrix (Fin n) κ ℝ}
    {S : Finset κ} {N : ℕ} {I : Multiset κ} (h : IsLocalSearchValidInput X S N I)
    {i : κ} (hi : i ∈ I) : i ∈ S := ((isLocalSearchValidInput_iff X S N I).mp h).2.1 i hi

theorem IsLocalSearchValidInput.det_ne_zero {n : ℕ} {κ : Type*} {X : Matrix (Fin n) κ ℝ}
    {S : Finset κ} {N : ℕ} {I : Multiset κ} (h : IsLocalSearchValidInput X S N I) :
    (gramMultiset X I).det ≠ 0 := ((isLocalSearchValidInput_iff X S N I).mp h).2.2

theorem IsLocalSearchValidInput.posDef {n : ℕ} {κ : Type*} {X : Matrix (Fin n) κ ℝ}
    {S : Finset κ} {N : ℕ} {I : Multiset κ} (h : IsLocalSearchValidInput X S N I) :
    (gramMultiset X I).PosDef :=
  (gramMultiset_posDef_iff_det_ne_zero X I).mpr h.det_ne_zero

theorem IsLocalSearchValidInput.le_N {n : ℕ} {κ : Type*}
    {X : Matrix (Fin n) κ ℝ} {S : Finset κ} {N : ℕ} {I : Multiset κ}
    (h : IsLocalSearchValidInput X S N I) : n ≤ N :=
  h.card_eq ▸ le_card_of_gramMultiset_det_ne_zero h.det_ne_zero

theorem isLocalSearchStationary_def {n : ℕ} {κ : Type*} (X : Matrix (Fin n) κ ℝ) (S : Finset κ)
    (I : Multiset κ) :
    IsLocalSearchStationary X S I ↔
      ∀ i ∈ I, ∀ j ∈ S,
        (gramMultiset X I - ProbabilityTheory.elemInfoMatrix (col X i) +
          ProbabilityTheory.elemInfoMatrix (col X j)).det ≤ (gramMultiset X I).det :=
  isLocalSearchStationary_iff X S I

/-- Existence of a valid size-`N` initial multi-subset `I₀` supported on `primalSupport u_star`
for any KKT pair `(u_star, H_star)` whenever `n ≥ 1` and `n ≤ N`. -/
theorem exists_validLocalSearchInit_of_kkt {n : ℕ} {κ : Type*} [NeZero n] [Fintype κ]
    [DecidableEq κ] {X : Matrix (Fin n) κ ℝ} {u_star : κ → ℝ} {H_star : Matrix (Fin n) (Fin n) ℝ}
    (h : IsKKTPair X u_star H_star) {N : ℕ} (hN : n ≤ N) :
    ∃ I₀ : Multiset κ, IsLocalSearchValidInput X (primalSupport u_star) N I₀ := by
  let S := primalSupport u_star
  let M₀ : Finset S := initCoreSubset h.rank_submatrix_primalSupport
  have hM₀_card : M₀.card = n := initCoreSubset_card h.rank_submatrix_primalSupport
  obtain ⟨i₀, _⟩ : M₀.Nonempty := Finset.card_pos.mp (hM₀_card.symm ▸ NeZero.pos n)
  let I₀ : Multiset κ := M₀.val.map Subtype.val + Multiset.replicate (N - n) i₀.1
  refine ⟨I₀, (isLocalSearchValidInput_iff X S N I₀).mpr ⟨?_, ?_, ?_⟩⟩
  · simp [I₀, hM₀_card, hN]
  · intro i hi
    rcases Multiset.mem_add.mp hi with hiM | hir
    · obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hiM; exact a.2
    · rw [(Multiset.mem_replicate.mp hir).2]; exact i₀.2
  · have hN_real_pos : (0 : ℝ) < (N : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (NeZero.pos n) hN)
    have hM_pd : (fisherMatrix X (multisetWeights N I₀)).PosDef := by
      rw [fisherMatrix_posDef_iff_span_support_eq_top X (fun i ↦ by
        rw [multisetWeights_apply]; exact div_nonneg (Nat.cast_nonneg _) hN_real_pos.le),
        eq_top_iff, ← (rank_eq_iff_span_col_eq_top _).mp
          (initCoreSubset_rank h.rank_submatrix_primalSupport)]
      refine Submodule.span_mono ?_
      rintro _ ⟨j, rfl⟩
      have hj_mem : j.1.1 ∈ I₀ :=
        Multiset.mem_add.mpr (Or.inl (Multiset.mem_map.mpr ⟨j.1, j.2, rfl⟩))
      exact ⟨j.1.1, by
        change 0 < multisetWeights N I₀ j.1.1
        rw [multisetWeights_apply]
        exact div_pos (Nat.cast_pos.mpr (Multiset.count_pos.mpr hj_mem)) hN_real_pos, rfl⟩
    have hG_eq : gramMultiset X I₀ = (N : ℝ) • fisherMatrix X (multisetWeights N I₀) := by
      rw [fisherMatrix_multisetWeights, one_div, smul_smul, mul_inv_cancel₀ hN_real_pos.ne',
        one_smul]
    exact (hG_eq ▸ hM_pd.smul hN_real_pos).det_pos.ne'

/-- Finiteness of the family of size-`N` multi-subsets of a finite set `S`. -/
theorem finite_multiset_card_subset {κ : Type*} (S : Finset κ) (N : ℕ) :
    {I : Multiset κ | I.card = N ∧ ∀ i ∈ I, i ∈ S}.Finite := by
  classical
  let φ : (Fin N → S) → Multiset κ := fun f ↦ Finset.univ.val.map fun k ↦ (f k).1
  refine (Set.finite_range φ).subset fun I ⟨hcard, hmem⟩ ↦ ?_
  obtain ⟨L, rfl⟩ := Quotient.exists_rep I
  have hlen : L.length = N := by simpa using hcard
  subst hlen
  refine ⟨fun k ↦ ⟨L.get k, hmem _ (Multiset.mem_coe.mpr (List.get_mem L k))⟩, ?_⟩
  have huniv : (Finset.univ : Finset (Fin L.length)).val =
      (List.finRange L.length : Multiset (Fin L.length)) := by
    ext k; simp [List.count_finRange]
  dsimp only [φ]
  rw [huniv, Multiset.map_coe, List.map_get_finRange]
  rfl

/-- Strict single-exchange step relation used for well-founded recursion of local search. -/
private def exchangeStepRel {n : ℕ} {κ : Type*} (X : Matrix (Fin n) κ ℝ)
    (S : Finset κ) (I' I : Multiset κ) : Prop :=
  I'.card = I.card ∧ (∀ k ∈ I', k ∈ S) ∧ (gramMultiset X I).det < (gramMultiset X I').det

private lemma wellFounded_exchangeStepRel {n : ℕ} {κ : Type*}
    (X : Matrix (Fin n) κ ℝ) (S : Finset κ) :
    WellFounded (exchangeStepRel X S) := by
  classical
  let F : ℕ → Finset (Multiset κ) := fun N ↦ (finite_multiset_card_subset S N).toFinset
  let score : Multiset κ → ℕ := fun I ↦
    ((F I.card).filter fun J ↦ (gramMultiset X I).det < (gramMultiset X J).det).card
  refine Subrelation.wf (r := InvImage (· < ·) score) (fun {I' I} ⟨hcard', hmem', hlt⟩ ↦ ?_)
    (InvImage.wf score Nat.lt_wfRel.wf)
  have hI'_F : I' ∈ F I.card :=
    (finite_multiset_card_subset S I.card).mem_toFinset.mpr ⟨hcard', hmem'⟩
  have hsub :
      ((F I'.card).filter fun J ↦ (gramMultiset X I').det < (gramMultiset X J).det) ⊆
        ((F I.card).filter fun J ↦ (gramMultiset X I).det < (gramMultiset X J).det) := by
    intro J hJ
    rcases Finset.mem_filter.mp hJ with ⟨hJF, hlt'⟩
    exact Finset.mem_filter.mpr ⟨hcard' ▸ hJF, hlt.trans hlt'⟩
  exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr
    ⟨I', Finset.mem_filter.mpr ⟨hI'_F, hlt⟩, fun hm ↦ lt_irrefl _ (Finset.mem_filter.mp hm).2⟩)

private lemma card_erase_cons {κ : Type*} [DecidableEq κ] {I : Multiset κ} {i : κ} (hi : i ∈ I)
    (j : κ) : (j ::ₘ I.erase i).card = I.card := by
  have hpos : 0 < I.card := Multiset.card_pos_iff_exists_mem.mpr ⟨i, hi⟩
  rw [Multiset.card_cons, Multiset.card_erase_of_mem hi, Nat.pred_eq_sub_one]; omega

private lemma mem_support_erase_cons {κ : Type*} [DecidableEq κ] {S : Finset κ} {I : Multiset κ}
    (hIS : ∀ k ∈ I, k ∈ S) {i j : κ} (hj : j ∈ S) :
    ∀ k ∈ j ::ₘ I.erase i, k ∈ S := fun k hk ↦
  (Multiset.mem_cons.mp hk).elim (fun h ↦ h ▸ hj) fun hk' ↦ hIS k (Multiset.mem_of_mem_erase hk')

private noncomputable def exchangeSearch {n : ℕ} {κ : Type*} [DecidableEq κ]
    (X : Matrix (Fin n) κ ℝ) (S : Finset κ)
    (chooseStep : ∀ I : Multiset κ, ¬ IsLocalSearchStationary X S I →
      {p : κ × κ // p.1 ∈ I ∧ p.2 ∈ S ∧
        (gramMultiset X I).det < (gramMultiset X (p.2 ::ₘ I.erase p.1)).det})
    (I₀ : Multiset κ) : Matrix (Fin n) (Fin n) ℝ × Multiset κ :=
  (wellFounded_exchangeStepRel X S).fix (fun I rec ↦ by
    classical
    exact if h : (∀ k ∈ I, k ∈ S) ∧ ¬ IsLocalSearchStationary X S I then
      let p := chooseStep I h.2
      rec (p.1.2 ::ₘ I.erase p.1.1)
        ⟨card_erase_cons p.2.1 p.1.2, mem_support_erase_cons h.1 p.2.2.1, p.2.2.2⟩
    else (gramMultiset X I, I)) I₀

private lemma exchangeSearch_eq_of_stationary {n : ℕ} {κ : Type*} [DecidableEq κ]
    (X : Matrix (Fin n) κ ℝ) (S : Finset κ)
    (chooseStep : ∀ I : Multiset κ, ¬ IsLocalSearchStationary X S I →
      {p : κ × κ // p.1 ∈ I ∧ p.2 ∈ S ∧
        (gramMultiset X I).det < (gramMultiset X (p.2 ::ₘ I.erase p.1)).det})
    {I : Multiset κ} (hstat : IsLocalSearchStationary X S I) :
    exchangeSearch X S chooseStep I = (gramMultiset X I, I) := by
  unfold exchangeSearch; rw [WellFounded.fix_eq]
  split_ifs with h
  · exact absurd hstat h.2
  · rfl

private lemma exchangeSearch_spec {n : ℕ} {κ : Type*} [DecidableEq κ]
    {X : Matrix (Fin n) κ ℝ} {S : Finset κ} {N : ℕ}
    (chooseStep : ∀ I : Multiset κ, ¬ IsLocalSearchStationary X S I →
      {p : κ × κ // p.1 ∈ I ∧ p.2 ∈ S ∧
        (gramMultiset X I).det < (gramMultiset X (p.2 ::ₘ I.erase p.1)).det})
    {I₀ : Multiset κ} (hvalid : IsLocalSearchValidInput X S N I₀) :
    (exchangeSearch X S chooseStep I₀).1 = gramMultiset X (exchangeSearch X S chooseStep I₀).2 ∧
      IsLocalSearchValidInput X S N (exchangeSearch X S chooseStep I₀).2 ∧
      (exchangeSearch X S chooseStep I₀).1.PosDef ∧
      (gramMultiset X I₀).det ≤ (exchangeSearch X S chooseStep I₀).1.det ∧
      IsLocalSearchStationary X S (exchangeSearch X S chooseStep I₀).2 := by
  induction I₀ using (wellFounded_exchangeStepRel X S).induction with
  | h J ih =>
    have hfix : exchangeSearch X S chooseStep J = _ :=
      WellFounded.fix_eq (wellFounded_exchangeStepRel X S) _ J
    rw [show exchangeSearch X S chooseStep J = _ from hfix]
    dsimp only
    split_ifs with hcond
    · set p := chooseStep J hcond.2
      set J' := p.1.2 ::ₘ J.erase p.1.1
      have hdet_gt : (gramMultiset X J).det < (gramMultiset X J').det := p.2.2.2
      have hstep : exchangeStepRel X S J' J :=
        ⟨card_erase_cons p.2.1 p.1.2, mem_support_erase_cons hcond.1 p.2.2.1, hdet_gt⟩
      have hval' : IsLocalSearchValidInput X S N J' :=
        (isLocalSearchValidInput_iff X S N J').mpr
          ⟨(card_erase_cons p.2.1 p.1.2).trans hvalid.card_eq,
            mem_support_erase_cons hcond.1 p.2.2.1, (lt_trans hvalid.posDef.det_pos hdet_gt).ne'⟩
      change (exchangeSearch X S chooseStep J').1 =
        gramMultiset X (exchangeSearch X S chooseStep J').2 ∧ _
      rcases ih J' hstep hval' with ⟨hG, hv, hpd, hle, hst⟩
      exact ⟨hG, hv, hpd, hdet_gt.le.trans hle, hst⟩
    · exact ⟨rfl, hvalid, hvalid.posDef, le_rfl,
        by by_contra hns; exact hcond ⟨fun _ hk ↦ hvalid.mem_support hk, hns⟩⟩

private lemma exists_improving_exchange {n : ℕ} {κ : Type*} [DecidableEq κ]
    (X : Matrix (Fin n) κ ℝ) (S : Finset κ) {I : Multiset κ}
    (hns : ¬ IsLocalSearchStationary X S I) :
    ∃ p : κ × κ, p.1 ∈ I ∧ p.2 ∈ S ∧
      (gramMultiset X I).det < (gramMultiset X (p.2 ::ₘ I.erase p.1)).det := by
  rw [isLocalSearchStationary_iff] at hns
  push Not at hns
  rcases hns with ⟨i, hi, j, hj, hgt⟩
  exact ⟨(i, j), hi, hj, by rw [gramMultiset_erase_cons X hi j]; exact hgt⟩

/-- Single-exchange local search (`localSearch`): starting from `(G₀, I₀)` with `I₀ ⊆ S`,
repeatedly replaces some `i ∈ I` by `j ∈ S` whenever doing so strictly increases
`det (gramMultiset X I)`, returning `(gramMultiset X I, I)` once stationary. -/
noncomputable def localSearch {n : ℕ} {κ : Type*} [DecidableEq κ] (X : Matrix (Fin n) κ ℝ)
    (S : Finset κ) (I₀ : Multiset κ) : Matrix (Fin n) (Fin n) ℝ × Multiset κ :=
  exchangeSearch X S (fun _ hns ↦
    ⟨(exists_improving_exchange X S hns).choose, (exists_improving_exchange X S hns).choose_spec⟩)
    I₀

theorem localSearch_eq_of_stationary {n : ℕ} {κ : Type*} [DecidableEq κ]
    (X : Matrix (Fin n) κ ℝ) (S : Finset κ) {I : Multiset κ}
    (hstat : IsLocalSearchStationary X S I) :
    localSearch X S I = (gramMultiset X I, I) := exchangeSearch_eq_of_stationary X S _ hstat

/-- Full output invariants of `localSearch`: from any `IsLocalSearchValidInput X S N I₀`,
`localSearch X S I₀` returns `(G, I)` with `G = gramMultiset X I`, valid input invariants,
`G.PosDef`, nondecreasing determinant `(gramMultiset X I₀).det ≤ G.det`, and single-exchange
stationarity `IsLocalSearchStationary X S I`. -/
theorem localSearch_spec {n : ℕ} {κ : Type*} [DecidableEq κ] {X : Matrix (Fin n) κ ℝ}
    {S : Finset κ} {N : ℕ} {I₀ : Multiset κ} (hvalid : IsLocalSearchValidInput X S N I₀) :
    (localSearch X S I₀).1 = gramMultiset X (localSearch X S I₀).2 ∧
      IsLocalSearchValidInput X S N (localSearch X S I₀).2 ∧
      (localSearch X S I₀).1.PosDef ∧
      (gramMultiset X I₀).det ≤ (localSearch X S I₀).1.det ∧
      IsLocalSearchStationary X S (localSearch X S I₀).2 := exchangeSearch_spec _ hvalid

private lemma exists_bestExchange {n : ℕ} {κ : Type*} [DecidableEq κ]
    (X : Matrix (Fin n) κ ℝ) (S : Finset κ) {I : Multiset κ}
    (hns : ¬ IsLocalSearchStationary X S I) :
    ∃ p : κ × κ, p.1 ∈ I ∧ p.2 ∈ S ∧
      (gramMultiset X I).det < (gramMultiset X (p.2 ::ₘ I.erase p.1)).det ∧
      ∀ i ∈ I, ∀ j ∈ S,
        (gramMultiset X I - ProbabilityTheory.elemInfoMatrix (col X i) +
          ProbabilityTheory.elemInfoMatrix (col X j)).det - (gramMultiset X I).det ≤
        (gramMultiset X (p.2 ::ₘ I.erase p.1)).det - (gramMultiset X I).det := by
  let gain : κ × κ → ℝ := fun q ↦
    (gramMultiset X I - ProbabilityTheory.elemInfoMatrix (col X q.1) +
      ProbabilityTheory.elemInfoMatrix (col X q.2)).det - (gramMultiset X I).det
  obtain ⟨⟨i₀, j₀⟩, hi₀, hj₀, hgt₀⟩ := exists_improving_exchange X S hns
  obtain ⟨p, hpP, hpmax⟩ := (I.toFinset ×ˢ S).exists_max_image gain
    ⟨(i₀, j₀), Finset.mem_product.mpr ⟨Multiset.mem_toFinset.mpr hi₀, hj₀⟩⟩
  rcases Finset.mem_product.mp hpP with ⟨hp1, hp2⟩
  have hp1_I : p.1 ∈ I := Multiset.mem_toFinset.mp hp1
  have hmax : ∀ i ∈ I, ∀ j ∈ S, gain (i, j) ≤ gain p := fun i hi j hj ↦
    hpmax (i, j) (Finset.mem_product.mpr ⟨Multiset.mem_toFinset.mpr hi, hj⟩)
  have hgt_p : (gramMultiset X I).det < (gramMultiset X (p.2 ::ₘ I.erase p.1)).det := by
    rw [gramMultiset_erase_cons X hp1_I p.2]
    have h0 : 0 < gain (i₀, j₀) := by
      dsimp only [gain]; rw [← gramMultiset_erase_cons X hi₀ j₀]; exact sub_pos.mpr hgt₀
    exact sub_pos.mp (lt_of_lt_of_le h0 (hmax i₀ hi₀ j₀ hj₀))
  refine ⟨p, hp1_I, hp2, hgt_p, fun i hi j hj ↦ ?_⟩
  rw [gramMultiset_erase_cons X hp1_I p.2]
  exact hmax i hi j hj

private noncomputable def chooseBestExchange {n : ℕ} {κ : Type*} [DecidableEq κ]
    (X : Matrix (Fin n) κ ℝ) (S : Finset κ) {I : Multiset κ}
    (hns : ¬ IsLocalSearchStationary X S I) : κ × κ := (exists_bestExchange X S hns).choose

/-- Best-improvement single-exchange step (`bestLocalSearchStep`): when `I` is non-stationary,
performs the single exchange `(i_star, j_star) ∈ I × S` maximizing
`det(G - x_i x_iᵀ + x_j x_jᵀ) - det(G)`; otherwise returns `I` unchanged. -/
noncomputable def bestLocalSearchStep {n : ℕ} {κ : Type*} [DecidableEq κ]
    (X : Matrix (Fin n) κ ℝ) (S : Finset κ) (I : Multiset κ) : Multiset κ := by
  classical
  exact if hns : ¬ IsLocalSearchStationary X S I then
    (chooseBestExchange X S hns).2 ::ₘ I.erase (chooseBestExchange X S hns).1 else I

/-- Step-maximality of `bestLocalSearchStep`: at any non-stationary multi-subset `I ⊆ S`,
`bestLocalSearchStep X S I` strictly increases `det (gramMultiset X ·)` and maximizes the
determinant gain `det(G - x_i x_iᵀ + x_j x_jᵀ) - det(G)` over all `i ∈ I` and `j ∈ S`. -/
theorem bestLocalSearchStep_maximizes {n : ℕ} {κ : Type*} [DecidableEq κ]
    (X : Matrix (Fin n) κ ℝ) (S : Finset κ) {I : Multiset κ}
    (hns : ¬ IsLocalSearchStationary X S I) :
    ∃ i_star ∈ I, ∃ j_star ∈ S,
      bestLocalSearchStep X S I = j_star ::ₘ I.erase i_star ∧
      (gramMultiset X I).det < (gramMultiset X (bestLocalSearchStep X S I)).det ∧
      ∀ i ∈ I, ∀ j ∈ S,
        (gramMultiset X I - ProbabilityTheory.elemInfoMatrix (col X i) +
          ProbabilityTheory.elemInfoMatrix (col X j)).det - (gramMultiset X I).det ≤
        (gramMultiset X (bestLocalSearchStep X S I)).det - (gramMultiset X I).det := by
  have hspec := (exists_bestExchange X S hns).choose_spec
  let p := chooseBestExchange X S hns
  have hstep_eq : bestLocalSearchStep X S I = p.2 ::ₘ I.erase p.1 := by
    unfold bestLocalSearchStep; exact dite_eq_left fun hstat ↦ (hns hstat).elim
  exact ⟨p.1, hspec.1, p.2, hspec.2.1, hstep_eq, hstep_eq ▸ hspec.2.2.1,
    fun i hi j hj ↦ hstep_eq ▸ hspec.2.2.2 i hi j hj⟩

/-- Best-improvement single-exchange local search (`bestLocalSearch`): iteratively applies
`bestLocalSearchStep` while a strictly determinant-increasing exchange exists, returning
`(gramMultiset X I, I)` at termination. -/
noncomputable def bestLocalSearch {n : ℕ} {κ : Type*} [DecidableEq κ]
    (X : Matrix (Fin n) κ ℝ) (S : Finset κ) (I₀ : Multiset κ) :
    Matrix (Fin n) (Fin n) ℝ × Multiset κ :=
  exchangeSearch X S (fun _ hns ↦
    let h := (exists_bestExchange X S hns).choose_spec
    ⟨chooseBestExchange X S hns, h.1, h.2.1, h.2.2.1⟩) I₀

theorem bestLocalSearch_eq_of_stationary {n : ℕ} {κ : Type*} [DecidableEq κ]
    (X : Matrix (Fin n) κ ℝ) (S : Finset κ) {I : Multiset κ}
    (hstat : IsLocalSearchStationary X S I) :
    bestLocalSearch X S I = (gramMultiset X I, I) := exchangeSearch_eq_of_stationary X S _ hstat

/-- One-step recursion of `bestLocalSearch` along `bestLocalSearchStep` when `I ⊆ S` is
non-stationary. -/
theorem bestLocalSearch_eq_step_of_not_stationary {n : ℕ} {κ : Type*} [DecidableEq κ]
    (X : Matrix (Fin n) κ ℝ) (S : Finset κ) {I : Multiset κ}
    (hmem : ∀ k ∈ I, k ∈ S) (hns : ¬ IsLocalSearchStationary X S I) :
    bestLocalSearch X S I = bestLocalSearch X S (bestLocalSearchStep X S I) := by
  classical
  conv_lhs => unfold bestLocalSearch exchangeSearch
  rw [WellFounded.fix_eq, dite_eq_left ⟨hmem, hns⟩]
  have hstep : bestLocalSearchStep X S I =
      (chooseBestExchange X S hns).2 ::ₘ I.erase (chooseBestExchange X S hns).1 := by
    unfold bestLocalSearchStep; exact dite_eq_left hns
  rw [hstep]; rfl

/-- Full output invariants of `bestLocalSearch`: from any `IsLocalSearchValidInput X S N I₀`,
`bestLocalSearch X S I₀` returns `(G, I)` with `G = gramMultiset X I`, valid input invariants,
`G.PosDef`, nondecreasing determinant `(gramMultiset X I₀).det ≤ G.det`, and single-exchange
stationarity `IsLocalSearchStationary X S I`. -/
theorem bestLocalSearch_spec {n : ℕ} {κ : Type*} [DecidableEq κ] {X : Matrix (Fin n) κ ℝ}
    {S : Finset κ} {N : ℕ} {I₀ : Multiset κ} (hvalid : IsLocalSearchValidInput X S N I₀) :
    (bestLocalSearch X S I₀).1 = gramMultiset X (bestLocalSearch X S I₀).2 ∧
      IsLocalSearchValidInput X S N (bestLocalSearch X S I₀).2 ∧
      (bestLocalSearch X S I₀).1.PosDef ∧
      (gramMultiset X I₀).det ≤ (bestLocalSearch X S I₀).1.det ∧
      IsLocalSearchStationary X S (bestLocalSearch X S I₀).2 := exchangeSearch_spec _ hvalid

end MultiSubsetAndLocalSearch

end Papers.arxiv_2507_03210
