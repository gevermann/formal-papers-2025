module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Crouseilles, Zhen Hao, Liu Liu, "A
   Bi-fidelity numerical method for velocity discretization of Boltzmann equations",
   arXiv:2507.19945, https://arxiv.org/abs/2507.19945. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_19945.GramProjection

/-!
# Pivoted Cholesky Node Selection and Bi-Fidelity Approximation Error Analysis

This module formalizes, under standard Lean axioms, the pivoted Cholesky greedy point-selection
algorithm and bi-fidelity approximation error estimates of Crouseilles, Hao, and Liu
(`arXiv:2507.19945v1`, Section 3.3 and Section 4.1), building on
`Papers.arxiv-2507.19945.GramProjection`:

1. The deterministic step-by-step pivoted Cholesky greedy point-selection procedure, its exact
   orthonormal Gram-Schmidt / Schur-complement invariants, strict linear independence of selected
   nodes, greedy pivot dominance `|L ℓ j| ≤ L j j`, uniform `2 ^ |γ|` back-substitution bounds on
   projection coefficients, and stopping residual bounds.
2. Both spectral-constant and uniform greedy-constant bi-fidelity approximation error bounds in the
   pointwise spatial norm and the discrete spatial `ℓ²` norm, under both the norm-threshold
   stopping criterion and the literal squared-residual stopping criterion.
3. An explicit counterexample establishing that the literal squared-residual stopping test
   `w_ℓ < δ` yields an `O(√δ)` rather than `O(δ)` residual bound.

## Main declarations

* `Papers.arxiv_2507_19945.CholeskyState`, `Papers.arxiv_2507_19945.choleskyInit`,
  `Papers.arxiv_2507_19945.choleskyStepAt`, `Papers.arxiv_2507_19945.choleskyLoop`,
  `Papers.arxiv_2507_19945.pivotedCholeskyRun`: step-by-step pivoted Cholesky greedy selection.
* `Papers.arxiv_2507_19945.pivotedCholeskyNodes`,
  `Papers.arxiv_2507_19945.pivotedCholeskyNormNodes`,
  `Papers.arxiv_2507_19945.pivotedCholeskyFactor`: selected node subsets and Cholesky factor.
* `Papers.arxiv_2507_19945.linearIndependent_pivotedCholeskyNodes`,
  `Papers.arxiv_2507_19945.abs_projCoeffs_pivotedCholesky_le`,
  `Papers.arxiv_2507_19945.sum_abs_projCoeffs_pivotedCholesky_le`: strict linear independence and
  uniform `2 ^ |γ|` greedy coefficient bounds.
* `Papers.arxiv_2507_19945.bfPointwise_error_le_spectral`,
  `Papers.arxiv_2507_19945.bfL2_error_le_spectral`,
  `Papers.arxiv_2507_19945.bfPointwise_error_le_cholesky`,
  `Papers.arxiv_2507_19945.bfL2_error_le_cholesky`,
  `Papers.arxiv_2507_19945.bfL2_error_le_cholesky_sqrt_dim`,
  `Papers.arxiv_2507_19945.bfPointwise_error_le_cholesky_sqrt`,
  `Papers.arxiv_2507_19945.bfL2_error_le_cholesky_sqrt`: pointwise and `ℓ²` bi-fidelity error
  estimates.
* `Papers.arxiv_2507_19945.not_exists_linear_delta_bound_literal_cholesky`: counterexample showing
  that under the literal squared-residual stopping test `w_ℓ < δ`, an `O(δ)` (rather than `O(√δ)`)
  error bound cannot hold uniformly as `δ → 0⁺`.

## Source correspondence

* `3_Bifidelity.tex`: Section 3.3 and Algorithm 3.2.
* `4_Analysis.tex`: Theorem 4.1, greedy stopping threshold Eq. (4.2), projection identities and
  residual bounds Eqs. (4.3)–(4.4), and coefficient bounds Eq. (4.7).

## Formalization Notes

* **Squared vs. unsquared residual threshold between Algorithm 3.2 and Eq. (4.2)**: In
  `arXiv:2507.19945v1`, Algorithm 3.2 (`3_Bifidelity.tex`, line 106 and line 109) initializes
  `w_ℓ = ‖f_ℓ‖_{\ell^2_x}^2`, updates `w_ℓ ← w_ℓ - L_{ℓ,n}^2` (line 118), and terminates when
  `\max_{ℓ ∈ {n, ..., N}} w_ℓ < δ`, so `w_ℓ` equals the *squared* orthogonal residual norm
  `‖f̃_{L,ℓ}‖_{\ell^2_{N_x}}^2`. In the proof of Theorem 4.1 (`4_Analysis.tex`, line 38 and Eq.
  (4.2) `\label{Delta}`), `w_ℓ` is referred to as the unsquared `\ell^2_{N_x}` norm of the residual
  and termination is written `\max \|\tilde{f}\|_{\ell^2_{N_x}} ≤ δ`, yielding `+ δ` in Theorem 4.1.
  Under Algorithm 3.2's literal test `w_ℓ < δ`, the residual norm bound is `√δ` rather than `δ`:
  `not_exists_linear_delta_bound_literal_cholesky` exhibits strictly positive ensembles on
  `N = N_x = M = 2` with `fH = fL` and `δ = ε / 2 < ε` where the reconstruction error is
  `√ε / 3 > ε / 2` for all `ε ∈ (0, 4/9)`. Both the norm-threshold formulation
  (`pivotedCholeskyNormNodes`, giving `+ δ`) and the literal Algorithm 3.2 formulation
  (`pivotedCholeskyNodes`, giving `+ √δ`) are proved in full.
-/

@[expose] public section

namespace Papers.arxiv_2507_19945

open Matrix
open scoped InnerProductSpace

/-! ### Section 3: Pivoted Cholesky Greedy Point Selection -/

section PivotedCholesky

variable {N N_x : ℕ}

/-- State of the pivoted Cholesky greedy point-selection algorithm on `Fin N`. -/
structure CholeskyState (N : ℕ) where
  /-- Cumulative column permutation mapping active/candidate slots to ensemble indices. -/
  perm : Equiv.Perm (Fin N)
  /-- Lower-triangular Cholesky factor in the permuted ordering. -/
  factor : Matrix (Fin N) (Fin N) ℝ
  /-- Current squared orthogonal residual norms on the candidate tail. -/
  weights : Fin N → ℝ
  /-- Number of pivots selected so far. -/
  count : ℕ

/-- Initial state of the pivoted Cholesky algorithm with `perm = refl`, `factor = 0`,
`weights ℓ = ‖fL ℓ‖ ^ 2`, and `count = 0`. -/
noncomputable def choleskyInit (fL : Fin N → EuclideanSpace ℝ (Fin N_x)) : CholeskyState N where
  perm := Equiv.refl (Fin N)
  factor := 0
  weights := fun ℓ ↦ ‖fL ℓ‖ ^ 2
  count := 0

/-- Candidate tail `{ℓ : Fin N | s ≤ ℓ}` at step `s` of pivoted Cholesky selection. -/
def choleskyTail (N s : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun ℓ : Fin N ↦ s ≤ (ℓ : ℕ)

lemma choleskyTail_nonempty {s : ℕ} (hs : s < N) : (choleskyTail N s).Nonempty :=
  ⟨⟨s, hs⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩

lemma mem_choleskyTail_iff {s : ℕ} {ℓ : Fin N} :
    ℓ ∈ choleskyTail N s ↔ s ≤ (ℓ : ℕ) := by
  simp [choleskyTail]

/-- For every positive threshold `0 < δ`, the guarded stopping test `m < δ ∨ m ≤ 0` is equivalent
to the literal comparison `m < δ`. -/
theorem choleskyStop_iff_lt_of_pos {m δ : ℝ} (hδ : 0 < δ) :
    (m < δ ∨ m ≤ 0) ↔ m < δ :=
  ⟨fun h ↦ h.elim id fun hm ↦ lt_of_le_of_lt hm hδ, Or.inl⟩

lemma choleskyMaxSet_nonempty {s : ℕ} (hs : s < N) (w : Fin N → ℝ) :
    ((choleskyTail N s).filter fun ℓ ↦
      w ℓ = (choleskyTail N s).sup' (choleskyTail_nonempty hs) w).Nonempty := by
  rcases Finset.exists_mem_eq_sup' (choleskyTail_nonempty hs) w with ⟨p, hp, hpeq⟩
  exact ⟨p, Finset.mem_filter.mpr ⟨hp, hpeq.symm⟩⟩

/-- Single greedy step at slot `s < N`: checks the maximum tail residual weight against `δ`, else
selects the smallest-index argmax pivot in `{s, ..., N - 1}`, exchanges slot `s` with the pivot in
`perm`, `factor`, and `weights`, and performs the column-`s` Cholesky / Schur-complement update. -/
noncomputable def choleskyStepAt (fL : Fin N → EuclideanSpace ℝ (Fin N_x)) (δ : ℝ)
    (s : ℕ) (hs : s < N) (st : CholeskyState N) : CholeskyState N :=
  let tail : Finset (Fin N) := choleskyTail N s
  let m : ℝ := tail.sup' (choleskyTail_nonempty hs) st.weights
  if m < δ ∨ m ≤ 0 then
    st
  else
    let maxSet : Finset (Fin N) := tail.filter fun ℓ ↦ st.weights ℓ = m
    let pivot : Fin N := maxSet.min' (choleskyMaxSet_nonempty hs st.weights)
    let sFin : Fin N := ⟨s, hs⟩
    let τ : Equiv.Perm (Fin N) := Equiv.swap sFin pivot
    let perm' := st.perm * τ
    let LSwap : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ st.factor (τ i) j
    let wSwap : Fin N → ℝ := fun i ↦ st.weights (τ i)
    let diag := Real.sqrt (wSwap sFin)
    let prevCols := Finset.univ.filter fun j : Fin N ↦ (j : ℕ) < s
    let r : Fin N → ℝ := fun ℓ ↦
      inner ℝ (fL (perm' ℓ)) (fL (perm' sFin)) - ∑ j ∈ prevCols, LSwap ℓ j * LSwap sFin j
    { perm := perm'
      factor := Matrix.of fun ℓ j ↦
        if j = sFin then
          if ℓ = sFin then diag
          else if s < (ℓ : ℕ) then r ℓ / diag
          else LSwap ℓ sFin
        else LSwap ℓ j
      weights := fun ℓ ↦ if s < (ℓ : ℕ) then wSwap ℓ - (r ℓ / diag) ^ 2 else wSwap ℓ
      count := s + 1 }

/-- Bounded recursion executing up to `K ≤ N` steps of pivoted Cholesky greedy selection. -/
noncomputable def choleskyLoop (fL : Fin N → EuclideanSpace ℝ (Fin N_x)) (δ : ℝ) :
    (K : ℕ) → K ≤ N → CholeskyState N
  | 0, _ => choleskyInit fL
  | K + 1, hK1 =>
    let st := choleskyLoop fL δ K (Nat.le_of_succ_le hK1)
    if st.count = K then choleskyStepAt fL δ K hK1 st else st

/-- Full execution of the pivoted Cholesky greedy algorithm with maximum node cap `M` and stopping
threshold `δ`. -/
noncomputable def pivotedCholeskyRun (fL : Fin N → EuclideanSpace ℝ (Fin N_x)) (M : ℕ) (δ : ℝ) :
    CholeskyState N :=
  choleskyLoop fL δ (min M N) (Nat.min_le_right M N)

/-- Subset `γ ⊆ Fin N` of velocity/ensemble nodes selected by pivoted Cholesky with cap `M` and
squared-residual stopping threshold `δ`. -/
noncomputable def pivotedCholeskyNodes (fL : Fin N → EuclideanSpace ℝ (Fin N_x)) (M : ℕ) (δ : ℝ) :
    Finset (Fin N) :=
  let st := pivotedCholeskyRun fL M δ
  (Finset.univ.filter fun j : Fin N ↦ (j : ℕ) < st.count).image st.perm

/-- Lower-triangular Cholesky factor matrix produced by `pivotedCholeskyRun fL M δ`, truncated to
the `count` selected columns. -/
noncomputable def pivotedCholeskyFactor (fL : Fin N → EuclideanSpace ℝ (Fin N_x)) (M : ℕ) (δ : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  (pivotedCholeskyRun fL M δ).factor

/-- Subset `γ ⊆ Fin N` selected by pivoted Cholesky under the unsquared `ℓ²` residual threshold
`‖f̃_ℓ‖ ≤ δ` (corresponding to `pivotedCholeskyNodes fL M (δ ^ 2)`). -/
noncomputable def pivotedCholeskyNormNodes (fL : Fin N → EuclideanSpace ℝ (Fin N_x)) (M : ℕ)
    (δ : ℝ) : Finset (Fin N) :=
  pivotedCholeskyNodes fL M (δ ^ 2)

lemma pivotedCholeskyNormNodes_def (fL : Fin N → EuclideanSpace ℝ (Fin N_x)) (M : ℕ) (δ : ℝ) :
    pivotedCholeskyNormNodes fL M δ = pivotedCholeskyNodes fL M (δ ^ 2) := rfl

/-- Span of the first `k` permuted ensemble vectors `{fL (π j) | (j : ℕ) < k}`. -/
noncomputable def choleskyPrefixSpan (fL : Fin N → EuclideanSpace ℝ (Fin N_x))
    (π : Equiv.Perm (Fin N)) (k : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin N_x)) :=
  Submodule.span ℝ ((fun j : Fin N ↦ fL (π j)) '' {j : Fin N | (j : ℕ) < k})

private lemma starProjection_eq_sum_of_orthonormal {k : ℕ}
    {q : Fin k → EuclideanSpace ℝ (Fin N_x)} (hq : Orthonormal ℝ q)
    {U : Submodule ℝ (EuclideanSpace ℝ (Fin N_x))} (hU : Submodule.span ℝ (Set.range q) = U)
    (x : EuclideanSpace ℝ (Fin N_x)) :
    U.starProjection x = ∑ j : Fin k, inner ℝ (q j) x • q j := by
  subst hU
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · intro w hw
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
      (fun c a _ ha ↦ by rw [inner_smul_right, ha, mul_zero]) hw
    rintro _ ⟨m, rfl⟩
    rw [inner_sub_left, sum_inner]
    have hsum : (∑ j : Fin k, inner ℝ (inner ℝ (q j) x • q j) (q m)) = inner ℝ (q m) x := by
      simp_rw [inner_smul_left, RCLike.conj_to_real, orthonormal_iff_ite.mp hq]; simp
    rw [hsum, real_inner_comm x (q m), sub_self]

private structure CholeskyLoopInv (fL : Fin N → EuclideanSpace ℝ (Fin N_x)) (δ : ℝ) (K : ℕ)
    (st : CholeskyState N) : Prop where
  count_le : st.count ≤ K
  count_le_N : st.count ≤ N
  zero_above_count : ∀ (ℓ j : Fin N), st.count ≤ (j : ℕ) → st.factor ℓ j = 0
  ortho_exists :
    ∃ q : Fin st.count → EuclideanSpace ℝ (Fin N_x),
      Orthonormal ℝ q ∧
      Submodule.span ℝ (Set.range q) = choleskyPrefixSpan fL st.perm st.count ∧
      (∀ (ℓ : Fin N) (j : Fin st.count),
        st.factor ℓ ⟨j.1, lt_of_lt_of_le j.2 count_le_N⟩ = inner ℝ (q j) (fL (st.perm ℓ))) ∧
      (∀ (ℓ : Fin N) (j : Fin st.count), (ℓ : ℕ) < j.1 →
        st.factor ℓ ⟨j.1, lt_of_lt_of_le j.2 count_le_N⟩ = 0) ∧
      (∀ j : Fin st.count,
        0 < st.factor ⟨j.1, lt_of_lt_of_le j.2 count_le_N⟩ ⟨j.1, lt_of_lt_of_le j.2 count_le_N⟩ ∧
          (0 < δ → δ ≤ (st.factor ⟨j.1, lt_of_lt_of_le j.2 count_le_N⟩
            ⟨j.1, lt_of_lt_of_le j.2 count_le_N⟩) ^ 2)) ∧
      (∀ (ℓ : Fin N) (j : Fin st.count),
        |st.factor ℓ ⟨j.1, lt_of_lt_of_le j.2 count_le_N⟩| ≤
          st.factor ⟨j.1, lt_of_lt_of_le j.2 count_le_N⟩ ⟨j.1, lt_of_lt_of_le j.2 count_le_N⟩)
  weights_eq : ∀ ℓ : Fin N, st.count ≤ (ℓ : ℕ) →
    st.weights ℓ =
      ‖fL (st.perm ℓ) -
        (choleskyPrefixSpan fL st.perm st.count).starProjection (fL (st.perm ℓ))‖ ^ 2
  stopped_bound : st.count < K → ∀ ℓ : Fin N, st.count ≤ (ℓ : ℕ) →
    st.weights ℓ < δ ∨ st.weights ℓ ≤ 0

private lemma choleskyPrefixSpan_zero (fL : Fin N → EuclideanSpace ℝ (Fin N_x))
    (π : Equiv.Perm (Fin N)) :
    choleskyPrefixSpan fL π 0 = ⊥ := by
  simp [choleskyPrefixSpan]

private lemma choleskyPrefixSpan_congr_swap (fL : Fin N → EuclideanSpace ℝ (Fin N_x))
    (π : Equiv.Perm (Fin N)) {s : ℕ} (hs : s < N) {p : Fin N} (hp : s ≤ (p : ℕ)) :
    choleskyPrefixSpan fL (π * Equiv.swap ⟨s, hs⟩ p) s = choleskyPrefixSpan fL π s := by
  unfold choleskyPrefixSpan
  congr 1; ext v
  simp only [Set.mem_image, Set.mem_ofPred_eq, Equiv.Perm.mul_apply]
  constructor <;> rintro ⟨j, hj, rfl⟩ <;> refine ⟨j, hj, ?_⟩ <;>
    rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ by simp [h] at hj) (fun h ↦ by omega)]

private lemma choleskyPrefixSpan_succ (fL : Fin N → EuclideanSpace ℝ (Fin N_x))
    (π : Equiv.Perm (Fin N)) {s : ℕ} (hs : s < N) :
    choleskyPrefixSpan fL π (s + 1) =
      choleskyPrefixSpan fL π s ⊔ Submodule.span ℝ {fL (π ⟨s, hs⟩)} := by
  unfold choleskyPrefixSpan
  rw [← Submodule.span_union]
  congr 1; ext v
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
    · exact Or.inl ⟨j, hlt, rfl⟩
    · exact Or.inr (by rw [show j = ⟨s, hs⟩ from Fin.ext heq])
  · rintro (⟨j, hj, rfl⟩ | rfl)
    · exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
    · exact ⟨⟨s, hs⟩, Nat.lt_succ_self s, rfl⟩

private lemma step_inv (fL : Fin N → EuclideanSpace ℝ (Fin N_x)) (δ : ℝ)
    {K : ℕ} (hK1 : K + 1 ≤ N) {st : CholeskyState N}
    (ih : CholeskyLoopInv fL δ K st) (hceq : st.count = K) :
    CholeskyLoopInv fL δ (K + 1) (choleskyStepAt fL δ K hK1 st) := by
  have hKN : K ≤ N := Nat.le_of_succ_le hK1
  let tail : Finset (Fin N) := choleskyTail N K
  let m : ℝ := tail.sup' (choleskyTail_nonempty hK1) st.weights
  by_cases hstop : m < δ ∨ m ≤ 0
  · have hstep : choleskyStepAt fL δ K hK1 st = st := by
      unfold choleskyStepAt; exact ite_eq_left_iff.mpr fun h ↦ absurd hstop h
    rw [hstep]
    refine
      { count_le := Nat.le_succ_of_le ih.count_le
        count_le_N := ih.count_le_N
        zero_above_count := ih.zero_above_count
        ortho_exists := ih.ortho_exists
        weights_eq := ih.weights_eq
        stopped_bound := fun _ ℓ hℓ ↦ ?_ }
    have hle_m : st.weights ℓ ≤ m :=
      Finset.le_sup' st.weights (mem_choleskyTail_iff.mpr (hceq ▸ hℓ))
    exact hstop.elim (fun hm ↦ Or.inl (lt_of_le_of_lt hle_m hm))
      (fun hm ↦ Or.inr (hle_m.trans hm))
  · push Not at hstop
    rcases hstop with ⟨hδ_le_m, hm_pos⟩
    let maxSet : Finset (Fin N) := tail.filter fun ℓ ↦ st.weights ℓ = m
    let pivot : Fin N := maxSet.min' (choleskyMaxSet_nonempty hK1 st.weights)
    have hpivot_mem : pivot ∈ maxSet := Finset.min'_mem maxSet _
    have hpivot_tail : K ≤ (pivot : ℕ) :=
      mem_choleskyTail_iff.mp (Finset.mem_filter.mp hpivot_mem).1
    have hpivot_wt : st.weights pivot = m := (Finset.mem_filter.mp hpivot_mem).2
    let sFin : Fin N := ⟨K, hK1⟩
    let τ : Equiv.Perm (Fin N) := Equiv.swap sFin pivot
    let perm' := st.perm * τ
    let LSwap : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ st.factor (τ i) j
    let wSwap : Fin N → ℝ := fun i ↦ st.weights (τ i)
    let diag := Real.sqrt (wSwap sFin)
    let prevCols := Finset.univ.filter fun j : Fin N ↦ (j : ℕ) < K
    let r : Fin N → ℝ := fun ℓ ↦
      inner ℝ (fL (perm' ℓ)) (fL (perm' sFin)) - ∑ j ∈ prevCols, LSwap ℓ j * LSwap sFin j
    let st' : CholeskyState N :=
      { perm := perm'
        factor := Matrix.of fun ℓ j ↦
          if j = sFin then
            if ℓ = sFin then diag
            else if K < (ℓ : ℕ) then r ℓ / diag
            else LSwap ℓ sFin
          else LSwap ℓ j
        weights := fun ℓ ↦ if K < (ℓ : ℕ) then wSwap ℓ - (r ℓ / diag) ^ 2 else wSwap ℓ
        count := K + 1 }
    have hstep_eq : choleskyStepAt fL δ K hK1 st = st' := by
      unfold choleskyStepAt
      have hnot : ¬ (m < δ ∨ m ≤ 0) := by push Not; exact ⟨hδ_le_m, hm_pos⟩
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
    rw [hstep_eq]
    have hw_sFin : wSwap sFin = m := by simp [wSwap, τ, sFin, hpivot_wt]
    have hdiag_pos : 0 < diag := Real.sqrt_pos.mpr (hw_sFin.symm ▸ hm_pos)
    have hdiag_sq : diag ^ 2 = m := by
      rw [← hw_sFin]; exact Real.sq_sqrt (le_of_lt (hw_sFin.symm ▸ hm_pos))
    have hV_eq : choleskyPrefixSpan fL perm' K = choleskyPrefixSpan fL st.perm K :=
      choleskyPrefixSpan_congr_swap fL st.perm hK1 hpivot_tail
    rcases ih.ortho_exists with ⟨q0, hq0_ortho, hq0_span, hq0_L, hq0_lt, hq0_diag, hq0_dom⟩
    let q : Fin K → EuclideanSpace ℝ (Fin N_x) := fun j ↦ q0 (Fin.cast hceq.symm j)
    have hq_ortho : Orthonormal ℝ q := hq0_ortho.comp (Fin.castOrderIso hceq.symm)
      (Fin.castOrderIso hceq.symm).injective
    have hq_span : Submodule.span ℝ (Set.range q) = choleskyPrefixSpan fL perm' K := by
      have hrng : Set.range q = Set.range q0 := by
        ext x; simp only [Set.mem_range, q]
        exact ⟨fun ⟨j, hj⟩ ↦ ⟨Fin.cast hceq.symm j, hj⟩,
          fun ⟨j, hj⟩ ↦ ⟨Fin.cast hceq j, by simp [hj]⟩⟩
      rw [hrng, hq0_span, hceq, hV_eq]
    have hLSwap_eq : ∀ (ℓ : Fin N) (j : Fin K),
        LSwap ℓ ⟨j.1, lt_of_lt_of_le j.2 hKN⟩ = inner ℝ (q j) (fL (perm' ℓ)) := by
      intro ℓ j; simpa [LSwap, perm', q] using hq0_L (τ ℓ) (Fin.cast hceq.symm j)
    have hτ_tail : ∀ ℓ : Fin N, K ≤ (ℓ : ℕ) → K ≤ (τ ℓ : ℕ) := by
      intro ℓ hℓ
      by_cases h1 : ℓ = sFin
      · subst h1; simpa [τ] using hpivot_tail
      · by_cases h2 : ℓ = pivot
        · subst h2; simp [τ, sFin]
        · simpa [τ, Equiv.swap_apply_of_ne_of_ne h1 h2] using hℓ
    have hwSwap_eq : ∀ ℓ : Fin N, K ≤ (ℓ : ℕ) →
        wSwap ℓ =
          ‖fL (perm' ℓ) - (choleskyPrefixSpan fL perm' K).starProjection (fL (perm' ℓ))‖ ^ 2 := by
      intro ℓ hℓ
      have hw := ih.weights_eq (τ ℓ) (hceq.symm ▸ hτ_tail ℓ hℓ)
      rwa [hceq, ← hV_eq] at hw
    have hwSwap_le_m : ∀ ℓ : Fin N, K ≤ (ℓ : ℕ) → wSwap ℓ ≤ m := fun ℓ hℓ ↦
      Finset.le_sup' st.weights (mem_choleskyTail_iff.mpr (hτ_tail ℓ hℓ))
    let u_s : EuclideanSpace ℝ (Fin N_x) :=
      fL (perm' sFin) - (choleskyPrefixSpan fL perm' K).starProjection (fL (perm' sFin))
    have hu_norm_sq : ‖u_s‖ ^ 2 = m := by rw [← hw_sFin, hwSwap_eq sFin le_rfl]
    have hu_norm : ‖u_s‖ = diag := by
      have h1 : Real.sqrt (‖u_s‖ ^ 2) = ‖u_s‖ := Real.sqrt_sq (norm_nonneg _)
      rw [hu_norm_sq, ← hw_sFin] at h1; exact h1.symm
    let q_s : EuclideanSpace ℝ (Fin N_x) := diag⁻¹ • u_s
    have hqs_norm : ‖q_s‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hdiag_pos), hu_norm,
        inv_mul_cancel₀ hdiag_pos.ne']
    have hqs_orth : q_s ∈ (choleskyPrefixSpan fL perm' K)ᗮ :=
      Submodule.smul_mem _ _ (Submodule.sub_starProjection_mem_orthogonal _)
    let q' : Fin (K + 1) → EuclideanSpace ℝ (Fin N_x) := Fin.snoc q q_s
    have hq'_ortho : Orthonormal ℝ q' := by
      rw [orthonormal_iff_ite]
      intro i j
      refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
      · simp [q', hqs_norm]
      · have hmem : q j₀ ∈ choleskyPrefixSpan fL perm' K :=
          hq_span ▸ Submodule.subset_span ⟨j₀, rfl⟩
        have h0 := Submodule.inner_right_of_mem_orthogonal hmem hqs_orth
        simp [q', (Fin.castSucc_lt_last j₀).ne', real_inner_comm (q j₀) q_s, h0]
      · have hmem : q i₀ ∈ choleskyPrefixSpan fL perm' K :=
          hq_span ▸ Submodule.subset_span ⟨i₀, rfl⟩
        simp [q', (Fin.castSucc_lt_last i₀).ne,
          Submodule.inner_right_of_mem_orthogonal hmem hqs_orth]
      · simpa [q', Fin.castSucc_inj] using orthonormal_iff_ite.mp hq_ortho i₀ j₀
    have hq'_span : Submodule.span ℝ (Set.range q') = choleskyPrefixSpan fL perm' (K + 1) := by
      have hrng : Set.range q' = Set.range q ∪ {q_s} := by
        ext x; simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff, q']
        constructor
        · rintro ⟨j, rfl⟩
          exact Fin.lastCases (Or.inr (by simp)) (fun j₀ ↦ Or.inl ⟨j₀, by simp⟩) j
        · rintro (⟨j₀, rfl⟩ | rfl)
          · exact ⟨j₀.castSucc, by simp⟩
          · exact ⟨Fin.last K, by simp⟩
      rw [hrng, Submodule.span_union, hq_span, choleskyPrefixSpan_succ fL perm' hK1]
      refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_) <;>
        rw [Submodule.span_singleton_le_iff_mem]
      · exact Submodule.smul_mem _ _ (Submodule.sub_mem _
          (Submodule.mem_sup_right (Submodule.subset_span rfl))
          (Submodule.mem_sup_left (Submodule.starProjection_apply_mem _ _)))
      · have heq : fL (perm' sFin) =
            (choleskyPrefixSpan fL perm' K).starProjection (fL (perm' sFin)) + diag • q_s := by
          simp [q_s, u_s, smul_smul, mul_inv_cancel₀ hdiag_pos.ne']
        rw [heq]
        exact add_mem (Submodule.mem_sup_left (Submodule.starProjection_apply_mem _ _))
          (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
    have hr_eq : ∀ ℓ : Fin N, r ℓ = inner ℝ u_s (fL (perm' ℓ)) := by
      intro ℓ
      have hproj_s := starProjection_eq_sum_of_orthonormal hq_ortho hq_span (fL (perm' sFin))
      have hsum_eq : (∑ j ∈ prevCols, LSwap ℓ j * LSwap sFin j) =
          inner ℝ (fL (perm' ℓ))
            ((choleskyPrefixSpan fL perm' K).starProjection (fL (perm' sFin))) := by
        rw [hproj_s, inner_sum]
        symm
        refine Finset.sum_bij (fun (j : Fin K) _ ↦ (⟨j.1, lt_of_lt_of_le j.2 hKN⟩ : Fin N))
          (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
          (fun j₁ _ j₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
          (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩) ?_
        intro j _
        rw [hLSwap_eq ℓ j, hLSwap_eq sFin j, inner_smul_right,
          real_inner_comm (fL (perm' ℓ)) (q j), mul_comm]
      simp only [r, u_s]
      rw [hsum_eq, ← inner_sub_right, real_inner_comm]
    have hfactor_sFin : ∀ ℓ : Fin N, st'.factor ℓ sFin = inner ℝ q_s (fL (perm' ℓ)) := by
      intro ℓ
      simp only [st', Matrix.of_apply, ↓reduceIte]
      by_cases hℓ_eq : ℓ = sFin
      · subst hℓ_eq
        simp only [↓reduceIte, q_s, inner_smul_left, RCLike.conj_to_real]
        have h_orth : inner ℝ u_s
            ((choleskyPrefixSpan fL perm' K).starProjection (fL (perm' sFin))) = 0 := by
          rw [real_inner_comm]
          exact Submodule.inner_right_of_mem_orthogonal
            (Submodule.starProjection_apply_mem _ _)
            (Submodule.sub_starProjection_mem_orthogonal _)
        have hu_in : inner ℝ u_s (fL (perm' sFin)) = m := by
          have hsplit : fL (perm' sFin) = u_s +
              (choleskyPrefixSpan fL perm' K).starProjection (fL (perm' sFin)) := by simp [u_s]
          conv_rhs => rw [← hu_norm_sq, ← real_inner_self_eq_norm_sq]
          rw [hsplit, inner_add_right, h_orth, add_zero]
        rw [hu_in, ← hdiag_sq, sq, inv_mul_cancel_left₀ hdiag_pos.ne']
      · simp only [hℓ_eq, ↓reduceIte]
        by_cases hgt : K < (ℓ : ℕ)
        · simp [hgt, hr_eq ℓ, q_s, inner_smul_left, div_eq_inv_mul]
        · simp only [hgt, ↓reduceIte]
          have hlt : (ℓ : ℕ) < K := by
            have : (ℓ : ℕ) ≠ K := fun hv ↦ hℓ_eq (Fin.ext hv)
            omega
          have hL0 : LSwap ℓ sFin = 0 :=
            ih.zero_above_count (τ ℓ) sFin (by simp [sFin, hceq])
          have h0 : inner ℝ q_s (fL (perm' ℓ)) = 0 := by
            rw [real_inner_comm]
            have hmem : fL (perm' ℓ) ∈
                ((fun j : Fin N ↦ fL (perm' j)) '' {j : Fin N | (j : ℕ) < K}) :=
              ⟨ℓ, hlt, rfl⟩
            exact Submodule.inner_right_of_mem_orthogonal
              (Submodule.subset_span hmem) hqs_orth
          rw [hL0, h0]
    refine
      { count_le := le_rfl
        count_le_N := hK1
        zero_above_count := fun ℓ j hj ↦ ?_
        ortho_exists := ⟨q', hq'_ortho, hq'_span, ?_, ?_, ?_, ?_⟩
        weights_eq := fun ℓ hℓ ↦ ?_
        stopped_bound := fun hlt ↦ absurd hlt (lt_irrefl _) }
    · have hj' : K + 1 ≤ (j : ℕ) := hj
      have hne : j ≠ sFin := fun h ↦ by
        have hv : (j : ℕ) = K := congrArg Fin.val h
        omega
      simp only [st', Matrix.of_apply, hne, ↓reduceIte, LSwap]
      exact ih.zero_above_count (τ ℓ) j (by omega)
    · intro ℓ j
      revert j
      refine Fin.lastCases ?_ (fun j₀ ↦ ?_)
      · simpa [q', sFin] using hfactor_sFin ℓ
      · have hne : (⟨j₀.1, lt_of_lt_of_le j₀.2 hKN⟩ : Fin N) ≠ sFin :=
          fun h ↦ j₀.2.ne (congrArg Fin.val h)
        change st'.factor ℓ ⟨j₀.castSucc.1, lt_of_lt_of_le j₀.castSucc.2 hK1⟩ =
          inner ℝ (q' j₀.castSucc) (fL (st'.perm ℓ))
        simpa [st', q', perm', hne] using hLSwap_eq ℓ j₀
    · intro ℓ j
      revert j
      refine Fin.lastCases ?_ (fun j₀ ↦ ?_)
      · intro hℓj
        have hℓK : (ℓ : ℕ) < K := by simpa [Fin.val_last] using hℓj
        change st'.factor ℓ sFin = 0
        rw [hfactor_sFin ℓ, real_inner_comm]
        have hmem : fL (perm' ℓ) ∈
            ((fun j : Fin N ↦ fL (perm' j)) '' {j : Fin N | (j : ℕ) < K}) :=
          ⟨ℓ, hℓK, rfl⟩
        exact Submodule.inner_right_of_mem_orthogonal
          (Submodule.subset_span hmem) hqs_orth
      · intro hℓj
        have hℓj0 : (ℓ : ℕ) < j₀.1 := by simpa [Fin.val_castSucc] using hℓj
        have hℓK : (ℓ : ℕ) < K := lt_trans hℓj0 j₀.2
        have hτℓ : τ ℓ = ℓ := Equiv.swap_apply_of_ne_of_ne
          (fun h ↦ hℓK.ne (congrArg Fin.val h))
          (fun h ↦ by
            have hv : (ℓ : ℕ) = (pivot : ℕ) := congrArg Fin.val h
            omega)
        have hne : (⟨j₀.1, lt_of_lt_of_le j₀.2 hKN⟩ : Fin N) ≠ sFin :=
          fun h ↦ j₀.2.ne (congrArg Fin.val h)
        change st'.factor ℓ ⟨j₀.1, lt_of_lt_of_le j₀.2 hKN⟩ = 0
        simpa [st', hne, LSwap, hτℓ] using hq0_lt ℓ (Fin.cast hceq.symm j₀) hℓj0
    · intro j
      revert j
      refine Fin.lastCases ?_ (fun j₀ ↦ ?_)
      · simp only [Fin.val_last, st', sFin, Matrix.of_apply, ↓reduceIte]
        exact ⟨hdiag_pos, fun _ ↦ hdiag_sq.symm ▸ hδ_le_m⟩
      · have hne : (⟨j₀.1, lt_of_lt_of_le j₀.2 hKN⟩ : Fin N) ≠ sFin :=
          fun h ↦ j₀.2.ne (congrArg Fin.val h)
        have hτj : τ ⟨j₀.1, lt_of_lt_of_le j₀.2 hKN⟩ = ⟨j₀.1, lt_of_lt_of_le j₀.2 hKN⟩ :=
          Equiv.swap_apply_of_ne_of_ne hne fun hp ↦ by
            have hjp : j₀.1 = (pivot : ℕ) := congrArg Fin.val hp
            have : K ≤ j₀.1 := hjp.symm ▸ hpivot_tail
            exact absurd this (not_le_of_gt j₀.2)
        change 0 < st'.factor ⟨j₀.1, lt_of_lt_of_le j₀.2 hKN⟩ ⟨j₀.1, lt_of_lt_of_le j₀.2 hKN⟩ ∧
          (0 < δ → δ ≤ (st'.factor ⟨j₀.1, lt_of_lt_of_le j₀.2 hKN⟩
            ⟨j₀.1, lt_of_lt_of_le j₀.2 hKN⟩) ^ 2)
        simpa [st', hne, LSwap, hτj] using hq0_diag (Fin.cast hceq.symm j₀)
    · intro ℓ j
      revert j
      refine Fin.lastCases ?_ (fun j₀ ↦ ?_)
      · change |st'.factor ℓ sFin| ≤ st'.factor sFin sFin
        have h_diag : st'.factor sFin sFin = diag := by simp [st', sFin]
        rw [hfactor_sFin ℓ, h_diag]
        by_cases hℓ_lt : (ℓ : ℕ) < K
        · have h0 : inner ℝ q_s (fL (perm' ℓ)) = 0 := by
            rw [real_inner_comm]
            have hmem : fL (perm' ℓ) ∈
                ((fun j : Fin N ↦ fL (perm' j)) '' {j : Fin N | (j : ℕ) < K}) :=
              ⟨ℓ, hℓ_lt, rfl⟩
            exact Submodule.inner_right_of_mem_orthogonal
              (Submodule.subset_span hmem) hqs_orth
          rw [h0, abs_zero]; exact hdiag_pos.le
        · have hK_le : K ≤ (ℓ : ℕ) := Nat.le_of_not_lt hℓ_lt
          have heq_in : inner ℝ q_s (fL (perm' ℓ)) =
              inner ℝ q_s (fL (perm' ℓ) -
                (choleskyPrefixSpan fL perm' K).starProjection (fL (perm' ℓ))) := by
            rw [inner_sub_right]
            have h0 : inner ℝ q_s
                ((choleskyPrefixSpan fL perm' K).starProjection (fL (perm' ℓ))) = 0 := by
              rw [real_inner_comm]
              exact Submodule.inner_right_of_mem_orthogonal
                (Submodule.starProjection_apply_mem _ _) hqs_orth
            rw [h0, sub_zero]
          rw [heq_in]
          calc
            |inner ℝ q_s (fL (perm' ℓ) -
                (choleskyPrefixSpan fL perm' K).starProjection (fL (perm' ℓ)))|
              ≤ ‖q_s‖ * ‖fL (perm' ℓ) -
                  (choleskyPrefixSpan fL perm' K).starProjection (fL (perm' ℓ))‖ :=
                abs_real_inner_le_norm _ _
            _ = Real.sqrt (wSwap ℓ) := by
                rw [hqs_norm, one_mul, hwSwap_eq ℓ hK_le, Real.sqrt_sq (norm_nonneg _)]
            _ ≤ Real.sqrt m := Real.sqrt_le_sqrt (hwSwap_le_m ℓ hK_le)
            _ = diag := by rw [← hw_sFin]
      · have hne : (⟨j₀.1, lt_of_lt_of_le j₀.2 hKN⟩ : Fin N) ≠ sFin :=
          fun h ↦ j₀.2.ne (congrArg Fin.val h)
        have hτj : τ ⟨j₀.1, lt_of_lt_of_le j₀.2 hKN⟩ = ⟨j₀.1, lt_of_lt_of_le j₀.2 hKN⟩ :=
          Equiv.swap_apply_of_ne_of_ne hne fun hp ↦ by
            have hjp : j₀.1 = (pivot : ℕ) := congrArg Fin.val hp
            have : K ≤ j₀.1 := hjp.symm ▸ hpivot_tail
            exact absurd this (not_le_of_gt j₀.2)
        change |st'.factor ℓ ⟨j₀.1, lt_of_lt_of_le j₀.2 hKN⟩| ≤
          st'.factor ⟨j₀.1, lt_of_lt_of_le j₀.2 hKN⟩ ⟨j₀.1, lt_of_lt_of_le j₀.2 hKN⟩
        simpa [st', hne, LSwap, hτj] using hq0_dom (τ ℓ) (Fin.cast hceq.symm j₀)
    · have hK_lt : K < (ℓ : ℕ) := Nat.lt_of_succ_le hℓ
      change (if K < (ℓ : ℕ) then wSwap ℓ - (r ℓ / diag) ^ 2 else wSwap ℓ) =
        ‖fL (perm' ℓ) -
          (choleskyPrefixSpan fL perm' (K + 1)).starProjection (fL (perm' ℓ))‖ ^ 2
      simp only [hK_lt, ↓reduceIte]
      have hproj_old := starProjection_eq_sum_of_orthonormal hq_ortho hq_span (fL (perm' ℓ))
      have hproj_new := starProjection_eq_sum_of_orthonormal hq'_ortho hq'_span (fL (perm' ℓ))
      have hsum_split : (choleskyPrefixSpan fL perm' (K + 1)).starProjection (fL (perm' ℓ)) =
          (choleskyPrefixSpan fL perm' K).starProjection (fL (perm' ℓ)) +
            inner ℝ q_s (fL (perm' ℓ)) • q_s := by
        rw [hproj_new, hproj_old, Fin.sum_univ_castSucc]; simp [q']
      let rem_old := fL (perm' ℓ) -
        (choleskyPrefixSpan fL perm' K).starProjection (fL (perm' ℓ))
      let rem_new := fL (perm' ℓ) -
        (choleskyPrefixSpan fL perm' (K + 1)).starProjection (fL (perm' ℓ))
      have hrem : rem_old = rem_new + inner ℝ q_s (fL (perm' ℓ)) • q_s := by
        simp [rem_old, rem_new, hsum_split, sub_add_eq_sub_sub]
      have horth_rem : inner ℝ rem_new (inner ℝ q_s (fL (perm' ℓ)) • q_s) = 0 := by
        have hqs_mem : inner ℝ q_s (fL (perm' ℓ)) • q_s ∈
            choleskyPrefixSpan fL perm' (K + 1) :=
          hq'_span ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.last K, by simp [q']⟩)
        exact Submodule.starProjection_inner_eq_zero _ _ hqs_mem
      have hpyth : ‖rem_old‖ ^ 2 = ‖rem_new‖ ^ 2 + ‖inner ℝ q_s (fL (perm' ℓ)) • q_s‖ ^ 2 := by
        rw [hrem, norm_add_sq_real, horth_rem, mul_zero, add_zero]
      have hterm : ‖inner ℝ q_s (fL (perm' ℓ)) • q_s‖ ^ 2 = (r ℓ / diag) ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, hqs_norm, mul_one, sq_abs, hr_eq ℓ]
        simp [q_s, inner_smul_left, div_eq_inv_mul]
      rw [hwSwap_eq ℓ (le_of_lt hK_lt), hpyth, hterm]; ring

private theorem choleskyLoop_inv (fL : Fin N → EuclideanSpace ℝ (Fin N_x)) (δ : ℝ) :
    ∀ (K : ℕ) (hKN : K ≤ N), CholeskyLoopInv fL δ K (choleskyLoop fL δ K hKN)
  | 0, h0 => by
    change CholeskyLoopInv fL δ 0 (choleskyInit fL)
    refine
      { count_le := le_rfl
        count_le_N := h0
        zero_above_count := fun _ _ _ ↦ rfl
        ortho_exists := ⟨Fin.elim0, ?_, ?_, fun _ j ↦ j.elim0,
          fun _ j ↦ j.elim0, fun j ↦ j.elim0, fun _ j ↦ j.elim0⟩
        weights_eq := fun ℓ _ ↦ ?_
        stopped_bound := fun hlt ↦ absurd hlt (Nat.not_lt_zero _) }
    · change Orthonormal ℝ (Fin.elim0 : Fin 0 → EuclideanSpace ℝ (Fin N_x))
      rw [orthonormal_iff_ite]; intro i; exact i.elim0
    · change Submodule.span ℝ (Set.range (Fin.elim0 : Fin 0 → EuclideanSpace ℝ (Fin N_x))) =
        choleskyPrefixSpan fL (Equiv.refl (Fin N)) 0
      simp [choleskyPrefixSpan_zero]
    · change ‖fL ℓ‖ ^ 2 =
        ‖fL ℓ - (choleskyPrefixSpan fL (Equiv.refl (Fin N)) 0).starProjection (fL ℓ)‖ ^ 2
      simp [choleskyPrefixSpan_zero]
  | K + 1, hK1 => by
    have hKN : K ≤ N := Nat.le_of_succ_le hK1
    let st := choleskyLoop fL δ K hKN
    have ih : CholeskyLoopInv fL δ K st := choleskyLoop_inv fL δ K hKN
    change CholeskyLoopInv fL δ (K + 1)
      (if st.count = K then choleskyStepAt fL δ K hK1 st else st)
    by_cases hceq : st.count = K
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hceq h]
      exact step_inv fL δ hK1 ih hceq
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hceq]
      exact
        { count_le := Nat.le_succ_of_le ih.count_le
          count_le_N := ih.count_le_N
          zero_above_count := ih.zero_above_count
          ortho_exists := ih.ortho_exists
          weights_eq := ih.weights_eq
          stopped_bound := fun _ ↦ ih.stopped_bound (lt_of_le_of_ne ih.count_le hceq) }

private theorem pivotedCholeskyRun_inv (fL : Fin N → EuclideanSpace ℝ (Fin N_x)) (M : ℕ) (δ : ℝ) :
    CholeskyLoopInv fL δ (min M N) (pivotedCholeskyRun fL M δ) :=
  choleskyLoop_inv fL δ (min M N) (Nat.min_le_right M N)

/-- The number of selected nodes `pivotedCholeskyNodes fL M δ` equals
`(pivotedCholeskyRun fL M δ).count`. -/
theorem card_pivotedCholeskyNodes (fL : Fin N → EuclideanSpace ℝ (Fin N_x)) (M : ℕ) (δ : ℝ) :
    (pivotedCholeskyNodes fL M δ).card = (pivotedCholeskyRun fL M δ).count := by
  have hinv := pivotedCholeskyRun_inv fL M δ
  unfold pivotedCholeskyNodes
  dsimp only
  rw [Finset.card_image_of_injective _ (pivotedCholeskyRun fL M δ).perm.injective]
  symm
  refine Eq.trans (Fintype.card_fin (pivotedCholeskyRun fL M δ).count).symm ?_
  change Finset.univ.card = _
  refine Finset.card_bij
    (fun (j : Fin (pivotedCholeskyRun fL M δ).count) _ ↦
      (⟨j.1, lt_of_lt_of_le j.2 hinv.count_le_N⟩ : Fin N))
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
    (fun j₁ _ j₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)) ?_
  intro j hj
  exact ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩

/-- The number of nodes selected by `pivotedCholeskyNodes fL M δ` is at most `min M N`. -/
theorem card_pivotedCholeskyNodes_le_min (fL : Fin N → EuclideanSpace ℝ (Fin N_x)) (M : ℕ)
    (δ : ℝ) :
    (pivotedCholeskyNodes fL M δ).card ≤ min M N := by
  rw [card_pivotedCholeskyNodes]; exact (pivotedCholeskyRun_inv fL M δ).count_le

/-- The number of nodes selected by `pivotedCholeskyNodes fL M δ` is at most `N`. -/
theorem card_pivotedCholeskyNodes_le (fL : Fin N → EuclideanSpace ℝ (Fin N_x)) (M : ℕ) (δ : ℝ) :
    (pivotedCholeskyNodes fL M δ).card ≤ N :=
  (card_pivotedCholeskyNodes_le_min fL M δ).trans (Nat.min_le_right M N)

/-- The span of `fL '' pivotedCholeskyNodes fL M δ` equals the prefix span of
`pivotedCholeskyRun`. -/
theorem span_pivotedCholeskyNodes_eq (fL : Fin N → EuclideanSpace ℝ (Fin N_x)) (M : ℕ) (δ : ℝ) :
    Submodule.span ℝ (fL '' (pivotedCholeskyNodes fL M δ : Set (Fin N))) =
      choleskyPrefixSpan fL (pivotedCholeskyRun fL M δ).perm
        (pivotedCholeskyRun fL M δ).count := by
  unfold pivotedCholeskyNodes choleskyPrefixSpan
  congr 1; ext v
  simp [Finset.coe_image, Finset.coe_filter, Set.image_image]

/-- Schur-complement inner-product identity for the pivoted Cholesky factor: for all `ℓ, m : Fin N`,
`∑ j < count, L ℓ j * L m j = ⟪Π_{V}(fL (π ℓ)), Π_{V}(fL (π m))⟫_ℝ`. -/
theorem pivotedCholesky_inner_starProjection_eq (fL : Fin N → EuclideanSpace ℝ (Fin N_x))
    (M : ℕ) (δ : ℝ) (ℓ m : Fin N) :
    let st := pivotedCholeskyRun fL M δ
    let V := Submodule.span ℝ (fL '' (pivotedCholeskyNodes fL M δ : Set (Fin N)))
    (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < st.count),
      st.factor ℓ j * st.factor m j) =
      inner ℝ (V.starProjection (fL (st.perm ℓ))) (V.starProjection (fL (st.perm m))) := by
  dsimp only
  have hinv := pivotedCholeskyRun_inv fL M δ
  rcases hinv.ortho_exists with ⟨q, hq_ortho, hq_span, hq_L, _, _, _⟩
  have hV : Submodule.span ℝ (Set.range q) =
      Submodule.span ℝ (fL '' (pivotedCholeskyNodes fL M δ : Set (Fin N))) :=
    hq_span.trans (span_pivotedCholeskyNodes_eq fL M δ).symm
  rw [starProjection_eq_sum_of_orthonormal hq_ortho hV (fL ((pivotedCholeskyRun fL M δ).perm ℓ)),
    starProjection_eq_sum_of_orthonormal hq_ortho hV (fL ((pivotedCholeskyRun fL M δ).perm m))]
  have hrhs :
      inner ℝ (∑ i : Fin (pivotedCholeskyRun fL M δ).count,
          inner ℝ (q i) (fL ((pivotedCholeskyRun fL M δ).perm ℓ)) • q i)
        (∑ j : Fin (pivotedCholeskyRun fL M δ).count,
          inner ℝ (q j) (fL ((pivotedCholeskyRun fL M δ).perm m)) • q j) =
      ∑ i : Fin (pivotedCholeskyRun fL M δ).count,
        inner ℝ (q i) (fL ((pivotedCholeskyRun fL M δ).perm ℓ)) *
          inner ℝ (q i) (fL ((pivotedCholeskyRun fL M δ).perm m)) := by
    simp_rw [sum_inner, inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      orthonormal_iff_ite.mp hq_ortho]; simp
  rw [hrhs]
  symm
  refine Finset.sum_bij
    (fun (i : Fin (pivotedCholeskyRun fL M δ).count) _ ↦
      (⟨i.1, lt_of_lt_of_le i.2 hinv.count_le_N⟩ : Fin N))
    (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
    (fun i₁ _ i₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩) ?_
  intro i _
  rw [hq_L ℓ i, hq_L m i]

/-- Exact Cholesky factorization `G_π = L_γ * L_γᵀ` on the selected nodes. -/
theorem pivotedCholesky_gram_eq (fL : Fin N → EuclideanSpace ℝ (Fin N_x)) (M : ℕ) (δ : ℝ)
    {ℓ m : Fin N} (hℓ : (ℓ : ℕ) < (pivotedCholeskyRun fL M δ).count)
    (hm : (m : ℕ) < (pivotedCholeskyRun fL M δ).count) :
    let st := pivotedCholeskyRun fL M δ
    (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < st.count),
      st.factor ℓ j * st.factor m j) =
      inner ℝ (fL (st.perm ℓ)) (fL (st.perm m)) := by
  dsimp only
  rw [pivotedCholesky_inner_starProjection_eq fL M δ ℓ m, span_pivotedCholeskyNodes_eq]
  have hmem_ℓ : fL ((pivotedCholeskyRun fL M δ).perm ℓ) ∈
      choleskyPrefixSpan fL (pivotedCholeskyRun fL M δ).perm (pivotedCholeskyRun fL M δ).count :=
    Submodule.subset_span ⟨ℓ, hℓ, rfl⟩
  have hmem_m : fL ((pivotedCholeskyRun fL M δ).perm m) ∈
      choleskyPrefixSpan fL (pivotedCholeskyRun fL M δ).perm (pivotedCholeskyRun fL M δ).count :=
    Submodule.subset_span ⟨m, hm, rfl⟩
  rw [Submodule.starProjection_eq_self_iff.mpr hmem_ℓ,
    Submodule.starProjection_eq_self_iff.mpr hmem_m]

/-- Schur-complement residual weight identity on the candidate tail: for `(ℓ : ℕ) ≥ st.count`,
`st.weights ℓ = ‖fL (st.perm ℓ) - Π_{V}(fL (st.perm ℓ))‖ ^ 2`. -/
theorem pivotedCholesky_weights_eq_residual_sq (fL : Fin N → EuclideanSpace ℝ (Fin N_x))
    (M : ℕ) (δ : ℝ) {ℓ : Fin N} (hℓ : (pivotedCholeskyRun fL M δ).count ≤ (ℓ : ℕ)) :
    let st := pivotedCholeskyRun fL M δ
    let V := Submodule.span ℝ (fL '' (pivotedCholeskyNodes fL M δ : Set (Fin N)))
    st.weights ℓ = ‖fL (st.perm ℓ) - V.starProjection (fL (st.perm ℓ))‖ ^ 2 := by
  dsimp only
  rw [span_pivotedCholeskyNodes_eq]
  exact (pivotedCholeskyRun_inv fL M δ).weights_eq ℓ hℓ

/-- Greedy pivot dominance: for every selected column `j < st.count` and every row `ℓ : Fin N`,
`0 < st.factor j j` and `|st.factor ℓ j| ≤ st.factor j j`. -/
theorem pivotedCholesky_abs_factor_le_diag (fL : Fin N → EuclideanSpace ℝ (Fin N_x))
    (M : ℕ) (δ : ℝ) (ℓ j : Fin N) (hj : (j : ℕ) < (pivotedCholeskyRun fL M δ).count) :
    let st := pivotedCholeskyRun fL M δ
    0 < st.factor j j ∧ |st.factor ℓ j| ≤ st.factor j j := by
  dsimp only
  have hinv := pivotedCholeskyRun_inv fL M δ
  rcases hinv.ortho_exists with ⟨_, _, _, _, _, hdiag, hdom⟩
  let jIdx : Fin (pivotedCholeskyRun fL M δ).count := ⟨j.1, hj⟩
  have hj_eq : (⟨jIdx.1, lt_of_lt_of_le jIdx.2 hinv.count_le_N⟩ : Fin N) = j := Fin.ext rfl
  exact ⟨by simpa [hj_eq] using (hdiag jIdx).1, by simpa [hj_eq] using hdom ℓ jIdx⟩

private noncomputable def choleskyNodeEquiv (fL : Fin N → EuclideanSpace ℝ (Fin N_x))
    (M : ℕ) (δ : ℝ) :
    Fin (pivotedCholeskyRun fL M δ).count ≃ pivotedCholeskyNodes fL M δ :=
  let st := pivotedCholeskyRun fL M δ
  have hle := (pivotedCholeskyRun_inv fL M δ).count_le_N
  { toFun := fun i ↦
      ⟨st.perm ⟨i.1, lt_of_lt_of_le i.2 hle⟩,
        Finset.mem_image.mpr ⟨⟨i.1, lt_of_lt_of_le i.2 hle⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩⟩
    invFun := fun k ↦
      ⟨(st.perm.symm k.1 : ℕ), by
        rcases Finset.mem_image.mp k.2 with ⟨j, hj, hjeq⟩
        have hsymm : st.perm.symm k.1 = j := by rw [← hjeq]; exact st.perm.symm_apply_apply j
        rw [hsymm]; exact (Finset.mem_filter.mp hj).2⟩
    left_inv := fun i ↦ by ext; simp
    right_inv := fun k ↦ by ext; simp }

/-- All vectors selected by `pivotedCholeskyNodes fL M δ` are strictly linearly independent for
every `fL`, `M`, and `δ` (since every accepted pivot has strictly positive diagonal entry). -/
theorem linearIndependent_pivotedCholeskyNodes (fL : Fin N → EuclideanSpace ℝ (Fin N_x))
    (M : ℕ) (δ : ℝ) :
    LinearIndependent ℝ (fun k : pivotedCholeskyNodes fL M δ ↦ fL k) := by
  have hinv := pivotedCholeskyRun_inv fL M δ
  rcases hinv.ortho_exists with ⟨q, _, _, hq_L, hq_lt, hq_diag, _⟩
  let e := choleskyNodeEquiv fL M δ
  rw [← linearIndependent_equiv e, Fintype.linearIndependent_iff]
  intro g hg
  have hg_in : ∀ m : Fin (pivotedCholeskyRun fL M δ).count,
      ∑ i : Fin (pivotedCholeskyRun fL M δ).count,
        g i * (pivotedCholeskyRun fL M δ).factor ⟨i.1, lt_of_lt_of_le i.2 hinv.count_le_N⟩
          ⟨m.1, lt_of_lt_of_le m.2 hinv.count_le_N⟩ = 0 := by
    intro m
    have h0 : inner ℝ (q m) (∑ i, g i • ((fun k : pivotedCholeskyNodes fL M δ ↦ fL k) (e i))) =
        0 := by
      simpa [Function.comp_def] using congrArg (inner ℝ (q m)) hg
    rw [inner_sum] at h0
    simpa [e, choleskyNodeEquiv, inner_smul_right, hq_L] using h0
  suffices hall : ∀ r : ℕ, ∀ i : Fin (pivotedCholeskyRun fL M δ).count,
      (pivotedCholeskyRun fL M δ).count - 1 - i.1 < r → g i = 0 from
    fun i ↦ hall (pivotedCholeskyRun fL M δ).count i (by omega)
  intro r
  induction r with
  | zero => intro _ hi; exact absurd hi (Nat.not_lt_zero _)
  | succ r ihr =>
    intro i hi
    have hrow := hg_in i
    have hsplit : (∑ a : Fin (pivotedCholeskyRun fL M δ).count,
        g a * (pivotedCholeskyRun fL M δ).factor ⟨a.1, lt_of_lt_of_le a.2 hinv.count_le_N⟩
          ⟨i.1, lt_of_lt_of_le i.2 hinv.count_le_N⟩) =
        g i * (pivotedCholeskyRun fL M δ).factor ⟨i.1, lt_of_lt_of_le i.2 hinv.count_le_N⟩
          ⟨i.1, lt_of_lt_of_le i.2 hinv.count_le_N⟩ := by
      rw [Finset.sum_eq_single i]
      · intro a _ hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · rw [hq_lt ⟨a.1, lt_of_lt_of_le a.2 hinv.count_le_N⟩ i hlt, mul_zero]
        · rw [ihr a (by omega), zero_mul]
      · intro hi_abs; exact absurd (Finset.mem_univ i) hi_abs
    rw [hsplit] at hrow
    exact (mul_eq_zero.mp hrow).resolve_right (hq_diag i).1.ne'

private lemma geom_sum_two_pow :
    ∀ r : ℕ, (1 : ℝ) + ∑ s ∈ Finset.range r, (2 : ℝ) ^ s = (2 : ℝ) ^ r
  | 0 => by simp
  | r + 1 => by rw [Finset.sum_range_succ, ← add_assoc, geom_sum_two_pow r]; ring

private lemma upper_tri_unit_dom_bound {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (b x : Fin n → ℝ)
    (htri : ∀ i j : Fin n, j.1 < i.1 → U i j = 0)
    (hdiag : ∀ i : Fin n, U i i = 1)
    (hU : ∀ i j : Fin n, |U i j| ≤ 1)
    (hb : ∀ i : Fin n, |b i| ≤ 1)
    (hUx : U *ᵥ x = b) :
    ∀ i : Fin n, |x i| ≤ (2 : ℝ) ^ (n - 1 - i.1) := by
  suffices hstrong : ∀ r : ℕ, ∀ i : Fin n, n - 1 - i.1 = r → |x i| ≤ (2 : ℝ) ^ r from
    fun i ↦ hstrong (n - 1 - i.1) i rfl
  intro r
  refine Nat.strongRecOn r (fun r ihr ↦ fun i hi ↦ ?_)
  have hrow := congrFun hUx i
  change (∑ j : Fin n, U i j * x j) = b i at hrow
  let gtSet := Finset.univ.filter fun j : Fin n ↦ i.1 < j.1
  have hsplit : (∑ j : Fin n, U i j * x j) = x i + ∑ j ∈ gtSet, U i j * x j := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j.1 ≤ i.1)]
    have hle_eq : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ i.1), U i j * x j) = x i := by
      rw [Finset.sum_eq_single i]
      · simp [hdiag i]
      · intro j hj hne
        rw [htri i j (lt_of_le_of_ne (Finset.mem_filter.mp hj).2 (Fin.val_ne_of_ne hne)), zero_mul]
      · intro hnot; simp at hnot
    have hgt_eq : Finset.univ.filter (fun j : Fin n ↦ ¬ j.1 ≤ i.1) = gtSet := by ext j; simp [gtSet]
    rw [hle_eq, hgt_eq]
  have hx_eq : x i = b i - ∑ j ∈ gtSet, U i j * x j := by linarith
  have hbij : (∑ j ∈ gtSet, (2 : ℝ) ^ (n - 1 - j.1)) = ∑ s ∈ Finset.range r, (2 : ℝ) ^ s := by
    refine Finset.sum_bij (fun (j : Fin n) _ ↦ n - 1 - j.1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro j hj
      have hij := (Finset.mem_filter.mp hj).2; have hjn := j.2
      rw [Finset.mem_range]; omega
    · intro j₁ hj₁ j₂ hj₂ heq
      have := (Finset.mem_filter.mp hj₁).2; have := (Finset.mem_filter.mp hj₂).2
      have := j₁.2; have := j₂.2; exact Fin.ext (by omega)
    · intro s hs
      rw [Finset.mem_range] at hs; have := i.2
      exact ⟨⟨n - 1 - s, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩
  calc
    |x i| = |b i - ∑ j ∈ gtSet, U i j * x j| := by rw [hx_eq]
    _ ≤ 1 + ∑ j ∈ gtSet, |U i j * x j| :=
        (abs_sub _ _).trans (add_le_add (hb i) (Finset.abs_sum_le_sum_abs _ _))
    _ ≤ 1 + ∑ j ∈ gtSet, (2 : ℝ) ^ (n - 1 - j.1) := by
        refine add_le_add le_rfl (Finset.sum_le_sum fun j hj ↦ ?_)
        have hij := (Finset.mem_filter.mp hj).2; have hjn := j.2
        have hxj := ihr (n - 1 - j.1) (by omega) j rfl
        rw [abs_mul]
        simpa using mul_le_mul (hU i j) hxj (abs_nonneg _) zero_le_one
    _ = (2 : ℝ) ^ r := by rw [hbij, geom_sum_two_pow r]

/-- Back-substitution coefficient bound in greedy pivot order: for `γ = pivotedCholeskyNodes fL M δ`
and each `i : Fin st.count`, `|projCoeffs fL γ ℓ (e i)| ≤ 2 ^ (st.count - 1 - i)`. -/
private theorem abs_projCoeffs_pivotedCholesky_idx_le
    (fL : Fin N → EuclideanSpace ℝ (Fin N_x)) (M : ℕ) (δ : ℝ) (ℓ : Fin N)
    (i : Fin (pivotedCholeskyRun fL M δ).count) :
    |projCoeffs fL (pivotedCholeskyNodes fL M δ) ℓ (choleskyNodeEquiv fL M δ i)| ≤
      (2 : ℝ) ^ ((pivotedCholeskyRun fL M δ).count - 1 - i.1) := by
  let γ := pivotedCholeskyNodes fL M δ
  let n₀ := (pivotedCholeskyRun fL M δ).count
  let e := choleskyNodeEquiv fL M δ
  have hinv := pivotedCholeskyRun_inv fL M δ
  rcases hinv.ortho_exists with ⟨q, hq_ortho, hq_span, hq_L, hq_lt, hq_diag, hq_dom⟩
  have hV : Submodule.span ℝ (Set.range q) = Submodule.span ℝ (fL '' (γ : Set (Fin N))) :=
    hq_span.trans (span_pivotedCholeskyNodes_eq fL M δ).symm
  let c : Fin n₀ → ℝ := fun a ↦ projCoeffs fL γ ℓ (e a)
  have hproj_eq : ∑ a : Fin n₀, c a • fL (e a) =
      (Submodule.span ℝ (fL '' (γ : Set (Fin N)))).starProjection (fL ℓ) := by
    rw [← lfProjection_eq_starProjection, lfProjection_def, ← Equiv.sum_comp e]
  let d : Fin n₀ → ℝ := fun j ↦
    (pivotedCholeskyRun fL M δ).factor ⟨j.1, lt_of_lt_of_le j.2 hinv.count_le_N⟩
      ⟨j.1, lt_of_lt_of_le j.2 hinv.count_le_N⟩
  let U : Matrix (Fin n₀) (Fin n₀) ℝ := Matrix.of fun j a ↦
    (pivotedCholeskyRun fL M δ).factor ⟨a.1, lt_of_lt_of_le a.2 hinv.count_le_N⟩
      ⟨j.1, lt_of_lt_of_le j.2 hinv.count_le_N⟩ / d j
  let b : Fin n₀ → ℝ := fun j ↦
    (pivotedCholeskyRun fL M δ).factor ((pivotedCholeskyRun fL M δ).perm.symm ℓ)
      ⟨j.1, lt_of_lt_of_le j.2 hinv.count_le_N⟩ / d j
  have hUc : U *ᵥ c = b := by
    ext j
    have hd_pos : 0 < d j := (hq_diag j).1
    have h1 : inner ℝ (q j) (∑ a : Fin n₀, c a • fL (e a)) =
        ∑ a : Fin n₀,
          (pivotedCholeskyRun fL M δ).factor ⟨a.1, lt_of_lt_of_le a.2 hinv.count_le_N⟩
            ⟨j.1, lt_of_lt_of_le j.2 hinv.count_le_N⟩ * c a := by
      rw [inner_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp [e, choleskyNodeEquiv, inner_smul_right, hq_L, mul_comm]
    have h2 : inner ℝ (q j) ((Submodule.span ℝ (fL '' (γ : Set (Fin N)))).starProjection (fL ℓ)) =
        (pivotedCholeskyRun fL M δ).factor ((pivotedCholeskyRun fL M δ).perm.symm ℓ)
          ⟨j.1, lt_of_lt_of_le j.2 hinv.count_le_N⟩ := by
      rw [starProjection_eq_sum_of_orthonormal hq_ortho hV (fL ℓ), inner_sum]
      rw [Finset.sum_eq_single j]
      · simp only [inner_smul_right, (orthonormal_iff_ite.mp hq_ortho) j j, ↓reduceIte, mul_one]
        have hperm : (pivotedCholeskyRun fL M δ).perm
            ((pivotedCholeskyRun fL M δ).perm.symm ℓ) = ℓ :=
          (pivotedCholeskyRun fL M δ).perm.apply_symm_apply ℓ
        simpa [hperm] using (hq_L ((pivotedCholeskyRun fL M δ).perm.symm ℓ) j).symm
      · intro a _ hne
        simp [inner_smul_right, (orthonormal_iff_ite.mp hq_ortho) j a, hne.symm]
      · intro hj_abs; exact absurd (Finset.mem_univ j) hj_abs
    have heq : (∑ a : Fin n₀,
        (pivotedCholeskyRun fL M δ).factor ⟨a.1, lt_of_lt_of_le a.2 hinv.count_le_N⟩
          ⟨j.1, lt_of_lt_of_le j.2 hinv.count_le_N⟩ * c a) =
        (pivotedCholeskyRun fL M δ).factor ((pivotedCholeskyRun fL M δ).perm.symm ℓ)
          ⟨j.1, lt_of_lt_of_le j.2 hinv.count_le_N⟩ := by
      rw [← h1, hproj_eq, h2]
    change (∑ a : Fin n₀, U j a * c a) = b j
    simp only [U, b, Matrix.of_apply, div_mul_eq_mul_div, ← Finset.sum_div, heq]
  refine upper_tri_unit_dom_bound U b c ?_ ?_ ?_ ?_ hUc i
  · intro j a hlt
    simp only [U, Matrix.of_apply]
    rw [hq_lt ⟨a.1, lt_of_lt_of_le a.2 hinv.count_le_N⟩ j hlt, zero_div]
  · intro j
    simp [U, d, div_self (hq_diag j).1.ne']
  · intro j a
    have hd_pos : 0 < d j := (hq_diag j).1
    simp only [U, Matrix.of_apply, abs_div, abs_of_pos hd_pos]
    exact (div_le_one hd_pos).mpr (hq_dom ⟨a.1, lt_of_lt_of_le a.2 hinv.count_le_N⟩ j)
  · intro j
    have hd_pos : 0 < d j := (hq_diag j).1
    simp only [b, abs_div, abs_of_pos hd_pos]
    exact (div_le_one hd_pos).mpr (hq_dom _ j)

/-- Uniform greedy pivot-dominance bound on each projection coefficient for
`γ = pivotedCholeskyNodes fL M δ`: `|projCoeffs fL γ ℓ k| ≤ 2 ^ (γ.card - 1)`. -/
theorem abs_projCoeffs_pivotedCholesky_le (fL : Fin N → EuclideanSpace ℝ (Fin N_x))
    (M : ℕ) (δ : ℝ) (ℓ : Fin N) (k : pivotedCholeskyNodes fL M δ) :
    |projCoeffs fL (pivotedCholeskyNodes fL M δ) ℓ k| ≤
      (2 : ℝ) ^ ((pivotedCholeskyNodes fL M δ).card - 1) := by
  let e := choleskyNodeEquiv fL M δ
  let i := e.symm k
  have hk : e i = k := e.apply_symm_apply k
  rw [← hk, card_pivotedCholeskyNodes]
  exact (abs_projCoeffs_pivotedCholesky_idx_le fL M δ ℓ i).trans
    (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))

/-- Uniform `ℓ¹` bound on the pivoted Cholesky projection coefficients:
`∑ k : γ, |projCoeffs fL γ ℓ k| ≤ 2 ^ γ.card - 1`. -/
theorem sum_abs_projCoeffs_pivotedCholesky_le (fL : Fin N → EuclideanSpace ℝ (Fin N_x))
    (M : ℕ) (δ : ℝ) (ℓ : Fin N) :
    (∑ k : pivotedCholeskyNodes fL M δ, |projCoeffs fL (pivotedCholeskyNodes fL M δ) ℓ k|) ≤
      (2 : ℝ) ^ (pivotedCholeskyNodes fL M δ).card - 1 := by
  let e := choleskyNodeEquiv fL M δ
  let n₀ := (pivotedCholeskyRun fL M δ).count
  rw [← Equiv.sum_comp e, card_pivotedCholeskyNodes]
  have hbij : (∑ i : Fin n₀, (2 : ℝ) ^ (n₀ - 1 - i.1)) = ∑ s ∈ Finset.range n₀, (2 : ℝ) ^ s := by
    refine Finset.sum_bij (fun (i : Fin n₀) _ ↦ n₀ - 1 - i.1)
      (fun i _ ↦ Finset.mem_range.mpr (by have := i.2; omega))
      (fun i₁ _ i₂ _ h ↦ Fin.ext (by have := i₁.2; have := i₂.2; omega))
      (fun s hs ↦ ⟨⟨n₀ - 1 - s, by rw [Finset.mem_range] at hs; omega⟩,
        Finset.mem_univ _, by rw [Finset.mem_range] at hs; dsimp; omega⟩)
      (fun _ _ ↦ rfl)
  have hsum_le : (∑ i : Fin n₀, |projCoeffs fL (pivotedCholeskyNodes fL M δ) ℓ (e i)|) ≤
      ∑ i : Fin n₀, (2 : ℝ) ^ (n₀ - 1 - i.1) :=
    Finset.sum_le_sum fun i _ ↦ abs_projCoeffs_pivotedCholesky_idx_le fL M δ ℓ i
  have hgeom := geom_sum_two_pow n₀
  linarith

/-- Uncapped stopping residual bound for `pivotedCholeskyNodes fL M δ`: when `N ≤ M` and `0 ≤ δ`,
every ensemble vector satisfies `‖fL ℓ - lfProjection fL γ ℓ‖ ≤ √δ`. -/
theorem norm_sub_lfProjection_pivotedCholeskyNodes_le (fL : Fin N → EuclideanSpace ℝ (Fin N_x))
    {M : ℕ} {δ : ℝ} (hNM : N ≤ M) (hδ : 0 ≤ δ) (ℓ : Fin N) :
    ‖fL ℓ - lfProjection fL (pivotedCholeskyNodes fL M δ) ℓ‖ ≤ Real.sqrt δ := by
  let st := pivotedCholeskyRun fL M δ
  let γ := pivotedCholeskyNodes fL M δ
  have hmin : min M N = N := Nat.min_eq_right hNM
  have hinv := pivotedCholeskyRun_inv fL M δ
  let idx : Fin N := st.perm.symm ℓ
  have hperm : st.perm idx = ℓ := st.perm.apply_symm_apply ℓ
  by_cases hlt : (idx : ℕ) < st.count
  · have hmem : ℓ ∈ γ := Finset.mem_image.mpr
      ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, hperm⟩
    rw [lfProjection_eq_self_of_mem fL hmem, sub_self, norm_zero]
    exact Real.sqrt_nonneg δ
  · have hge : st.count ≤ (idx : ℕ) := Nat.le_of_not_lt hlt
    have hcount_lt_min : st.count < min M N := by rw [hmin]; exact lt_of_le_of_lt hge idx.2
    have hstop := hinv.stopped_bound hcount_lt_min idx hge
    have hw_le : st.weights idx ≤ δ := hstop.elim le_of_lt fun hle0 ↦ hle0.trans hδ
    have hw_eq := pivotedCholesky_weights_eq_residual_sq fL M δ hge
    dsimp only at hw_eq
    rw [hperm, ← lfProjection_eq_starProjection] at hw_eq
    rw [← Real.sqrt_sq (norm_nonneg _), ← hw_eq]
    exact Real.sqrt_le_sqrt hw_le

/-- Coordinatewise stopping residual bound for `pivotedCholeskyNodes fL M δ` when `N ≤ M` and
`0 ≤ δ`. -/
theorem abs_sub_lfProjection_pivotedCholeskyNodes_le (fL : Fin N → EuclideanSpace ℝ (Fin N_x))
    {M : ℕ} {δ : ℝ} (hNM : N ≤ M) (hδ : 0 ≤ δ) (ℓ : Fin N) (i : Fin N_x) :
    |fL ℓ i - lfProjection fL (pivotedCholeskyNodes fL M δ) ℓ i| ≤ Real.sqrt δ := by
  have hcoord : |fL ℓ i - lfProjection fL (pivotedCholeskyNodes fL M δ) ℓ i| ≤
      ‖fL ℓ - lfProjection fL (pivotedCholeskyNodes fL M δ) ℓ‖ := by
    simpa [Real.norm_eq_abs] using
      PiLp.norm_apply_le (fL ℓ - lfProjection fL (pivotedCholeskyNodes fL M δ) ℓ) i
  exact hcoord.trans (norm_sub_lfProjection_pivotedCholeskyNodes_le fL hNM hδ ℓ)

/-- Uncapped stopping residual bound for `pivotedCholeskyNormNodes fL M δ`: when `N ≤ M` and
`0 ≤ δ`, every ensemble vector satisfies `‖fL ℓ - lfProjection fL γ ℓ‖ ≤ δ`. -/
theorem norm_sub_lfProjection_pivotedCholeskyNormNodes_le
    (fL : Fin N → EuclideanSpace ℝ (Fin N_x)) {M : ℕ} {δ : ℝ} (hNM : N ≤ M) (hδ : 0 ≤ δ)
    (ℓ : Fin N) :
    ‖fL ℓ - lfProjection fL (pivotedCholeskyNormNodes fL M δ) ℓ‖ ≤ δ := by
  simpa [pivotedCholeskyNormNodes_def, Real.sqrt_sq hδ] using
    norm_sub_lfProjection_pivotedCholeskyNodes_le fL hNM (sq_nonneg δ) ℓ

/-- Coordinatewise stopping residual bound for `pivotedCholeskyNormNodes fL M δ` when `N ≤ M` and
`0 ≤ δ`. -/
theorem abs_sub_lfProjection_pivotedCholeskyNormNodes_le
    (fL : Fin N → EuclideanSpace ℝ (Fin N_x)) {M : ℕ} {δ : ℝ} (hNM : N ≤ M) (hδ : 0 ≤ δ)
    (ℓ : Fin N) (i : Fin N_x) :
    |fL ℓ i - lfProjection fL (pivotedCholeskyNormNodes fL M δ) ℓ i| ≤ δ := by
  simpa [pivotedCholeskyNormNodes_def, Real.sqrt_sq hδ] using
    abs_sub_lfProjection_pivotedCholeskyNodes_le fL hNM (sq_nonneg δ) ℓ i

end PivotedCholesky

/-! ### Section 4: Bi-Fidelity Error Analysis and Erratum Counterexample -/

section ErrorAnalysis

variable {N N_x : ℕ}

/-- Spectral-constant pointwise bi-fidelity error bound for any selected node subset `γ`: if the
low-fidelity projection residual satisfies `‖fL ℓ - lfProjection fL γ ℓ‖ ≤ δ`, then
`|fH ℓ i - bfReconstruct fL fH γ ℓ i|` is bounded by
`(1 + √(|γ| / λ₀) * ‖fL ℓ‖) * max_m |fH m i - fL m i| + δ`. -/
theorem bfPointwise_error_le_spectral [NeZero N]
    (fL fH : Fin N → EuclideanSpace ℝ (Fin N_x)) (γ : Finset (Fin N)) {δ : ℝ}
    (ℓ : Fin N) (hres : ‖fL ℓ - lfProjection fL γ ℓ‖ ≤ δ) (i : Fin N_x) :
    |fH ℓ i - bfReconstruct fL fH γ ℓ i| ≤
      (1 + Real.sqrt (γ.card : ℝ) / Real.sqrt (minPosGramEigenvalue fL γ) * ‖fL ℓ‖) *
        (Finset.univ.sup' Finset.univ_nonempty fun m ↦ |fH m i - fL m i|) + δ := by
  set M_i := Finset.univ.sup' Finset.univ_nonempty fun m ↦ |fH m i - fL m i|
  have hM_nonneg : 0 ≤ M_i :=
    (abs_nonneg _).trans (Finset.le_sup' (fun m ↦ |fH m i - fL m i|) (Finset.mem_univ ℓ))
  have h1 : |fH ℓ i - fL ℓ i| ≤ M_i :=
    Finset.le_sup' (fun m ↦ |fH m i - fL m i|) (Finset.mem_univ ℓ)
  have h3 : |fL ℓ i - lfProjection fL γ ℓ i| ≤ δ := by
    have hcoord : |fL ℓ i - lfProjection fL γ ℓ i| ≤ ‖fL ℓ - lfProjection fL γ ℓ‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (fL ℓ - lfProjection fL γ ℓ) i
    exact hcoord.trans hres
  have hc_norm : Real.sqrt (∑ k : γ, (projCoeffs fL γ ℓ k) ^ 2) ≤
      Real.sqrt (minPosGramEigenvalue fL γ)⁻¹ * ‖fL ℓ‖ := by
    calc
      Real.sqrt (∑ k : γ, (projCoeffs fL γ ℓ k) ^ 2)
        ≤ Real.sqrt ((minPosGramEigenvalue fL γ)⁻¹ * ‖fL ℓ‖ ^ 2) :=
          Real.sqrt_le_sqrt (sum_projCoeffs_sq_le fL γ ℓ)
      _ = Real.sqrt (minPosGramEigenvalue fL γ)⁻¹ * Real.sqrt (‖fL ℓ‖ ^ 2) :=
          Real.sqrt_mul (inv_nonneg.mpr (minPosGramEigenvalue_pos fL γ).le) _
      _ = Real.sqrt (minPosGramEigenvalue fL γ)⁻¹ * ‖fL ℓ‖ := by
          rw [Real.sqrt_sq (norm_nonneg _)]
  have hdiff_l2 : Real.sqrt (∑ k : γ, (fL k i - fH k i) ^ 2) ≤
      Real.sqrt (γ.card : ℝ) * M_i := by
    have hsq : ∑ k : γ, (fL k i - fH k i) ^ 2 ≤ (γ.card : ℝ) * M_i ^ 2 := by
      calc
        ∑ k : γ, (fL k i - fH k i) ^ 2 ≤ ∑ _k : γ, M_i ^ 2 := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hle : |fL k.1 i - fH k.1 i| ≤ M_i := by
            rw [abs_sub_comm]
            exact Finset.le_sup' (fun m ↦ |fH m i - fL m i|) (Finset.mem_univ k.1)
          have hnn : 0 ≤ |fL k.1 i - fH k.1 i| := abs_nonneg _
          simpa [sq_abs] using sq_le_sq' (by linarith) hle
        _ = (γ.card : ℝ) * M_i ^ 2 := by simp
    calc
      Real.sqrt (∑ k : γ, (fL k i - fH k i) ^ 2)
        ≤ Real.sqrt ((γ.card : ℝ) * M_i ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (γ.card : ℝ) * M_i := by
          rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hM_nonneg]
  have h2 : |∑ k : γ, projCoeffs fL γ ℓ k * (fL k i - fH k i)| ≤
      Real.sqrt (γ.card : ℝ) / Real.sqrt (minPosGramEigenvalue fL γ) * ‖fL ℓ‖ * M_i := by
    calc
      |∑ k : γ, projCoeffs fL γ ℓ k * (fL k i - fH k i)|
        ≤ ∑ k : γ, |projCoeffs fL γ ℓ k| * |fL k i - fH k i| :=
          (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp [abs_mul])
      _ ≤ Real.sqrt (∑ k : γ, |projCoeffs fL γ ℓ k| ^ 2) *
            Real.sqrt (∑ k : γ, |fL k i - fH k i| ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ = Real.sqrt (∑ k : γ, (projCoeffs fL γ ℓ k) ^ 2) *
            Real.sqrt (∑ k : γ, (fL k i - fH k i) ^ 2) := by simp [sq_abs]
      _ ≤ (Real.sqrt (minPosGramEigenvalue fL γ)⁻¹ * ‖fL ℓ‖) *
            (Real.sqrt (γ.card : ℝ) * M_i) :=
          mul_le_mul hc_norm hdiff_l2 (Real.sqrt_nonneg _)
            (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      _ = Real.sqrt (γ.card : ℝ) / Real.sqrt (minPosGramEigenvalue fL γ) * ‖fL ℓ‖ * M_i := by
          rw [Real.sqrt_inv, div_eq_mul_inv]; ring
  rw [sub_bfReconstruct_apply_eq]
  have htri :
      |(fH ℓ i - fL ℓ i) + (∑ k : γ, projCoeffs fL γ ℓ k * (fL k i - fH k i)) +
          (fL ℓ i - lfProjection fL γ ℓ i)| ≤
        |fH ℓ i - fL ℓ i| + |∑ k : γ, projCoeffs fL γ ℓ k * (fL k i - fH k i)| +
          |fL ℓ i - lfProjection fL γ ℓ i| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith

/-- Spectral-constant spatial `ℓ²` bi-fidelity error bound for any selected node subset `γ`: if
`‖fL ℓ - lfProjection fL γ ℓ‖ ≤ δ`, then
`‖fH ℓ - bfReconstruct fL fH γ ℓ‖ ≤ (1 + √(|γ| / λ₀) * ‖fL ℓ‖) * max_m ‖fH m - fL m‖ + δ`. -/
theorem bfL2_error_le_spectral [NeZero N]
    (fL fH : Fin N → EuclideanSpace ℝ (Fin N_x)) (γ : Finset (Fin N)) {δ : ℝ}
    (ℓ : Fin N) (hres : ‖fL ℓ - lfProjection fL γ ℓ‖ ≤ δ) :
    ‖fH ℓ - bfReconstruct fL fH γ ℓ‖ ≤
      (1 + Real.sqrt (γ.card : ℝ) / Real.sqrt (minPosGramEigenvalue fL γ) * ‖fL ℓ‖) *
        (Finset.univ.sup' Finset.univ_nonempty fun m ↦ ‖fH m - fL m‖) + δ := by
  set M_2 := Finset.univ.sup' Finset.univ_nonempty fun m ↦ ‖fH m - fL m‖
  have hM_nonneg : 0 ≤ M_2 :=
    (norm_nonneg _).trans (Finset.le_sup' (fun m ↦ ‖fH m - fL m‖) (Finset.mem_univ ℓ))
  have h1 : ‖fH ℓ - fL ℓ‖ ≤ M_2 :=
    Finset.le_sup' (fun m ↦ ‖fH m - fL m‖) (Finset.mem_univ ℓ)
  have hc_norm : Real.sqrt (∑ k : γ, (projCoeffs fL γ ℓ k) ^ 2) ≤
      Real.sqrt (minPosGramEigenvalue fL γ)⁻¹ * ‖fL ℓ‖ := by
    calc
      Real.sqrt (∑ k : γ, (projCoeffs fL γ ℓ k) ^ 2)
        ≤ Real.sqrt ((minPosGramEigenvalue fL γ)⁻¹ * ‖fL ℓ‖ ^ 2) :=
          Real.sqrt_le_sqrt (sum_projCoeffs_sq_le fL γ ℓ)
      _ = Real.sqrt (minPosGramEigenvalue fL γ)⁻¹ * ‖fL ℓ‖ := by
          rw [Real.sqrt_mul (inv_nonneg.mpr (minPosGramEigenvalue_pos fL γ).le),
            Real.sqrt_sq (norm_nonneg _)]
  have hdiff_l2 : Real.sqrt (∑ k : γ, ‖fL k - fH k‖ ^ 2) ≤ Real.sqrt (γ.card : ℝ) * M_2 := by
    have hsq : ∑ k : γ, ‖fL k - fH k‖ ^ 2 ≤ (γ.card : ℝ) * M_2 ^ 2 := by
      calc
        ∑ k : γ, ‖fL k - fH k‖ ^ 2 ≤ ∑ _k : γ, M_2 ^ 2 := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hle : ‖fL k.1 - fH k.1‖ ≤ M_2 := by
            rw [norm_sub_rev]
            exact Finset.le_sup' (fun m ↦ ‖fH m - fL m‖) (Finset.mem_univ k.1)
          exact sq_le_sq' (by linarith [norm_nonneg (fL k.1 - fH k.1), hM_nonneg]) hle
        _ = (γ.card : ℝ) * M_2 ^ 2 := by simp
    calc
      Real.sqrt (∑ k : γ, ‖fL k - fH k‖ ^ 2)
        ≤ Real.sqrt ((γ.card : ℝ) * M_2 ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (γ.card : ℝ) * M_2 := by
          rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hM_nonneg]
  have h2 : ‖∑ k : γ, projCoeffs fL γ ℓ k • (fL k - fH k)‖ ≤
      Real.sqrt (γ.card : ℝ) / Real.sqrt (minPosGramEigenvalue fL γ) * ‖fL ℓ‖ * M_2 := by
    calc
      ‖∑ k : γ, projCoeffs fL γ ℓ k • (fL k - fH k)‖
        ≤ ∑ k : γ, ‖projCoeffs fL γ ℓ k • (fL k - fH k)‖ := norm_sum_le _ _
      _ = ∑ k : γ, |projCoeffs fL γ ℓ k| * ‖fL k - fH k‖ := by simp [norm_smul]
      _ ≤ Real.sqrt (∑ k : γ, |projCoeffs fL γ ℓ k| ^ 2) *
            Real.sqrt (∑ k : γ, ‖fL k - fH k‖ ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ = Real.sqrt (∑ k : γ, (projCoeffs fL γ ℓ k) ^ 2) *
            Real.sqrt (∑ k : γ, ‖fL k - fH k‖ ^ 2) := by simp [sq_abs]
      _ ≤ (Real.sqrt (minPosGramEigenvalue fL γ)⁻¹ * ‖fL ℓ‖) *
            (Real.sqrt (γ.card : ℝ) * M_2) :=
          mul_le_mul hc_norm hdiff_l2 (Real.sqrt_nonneg _)
            (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      _ = Real.sqrt (γ.card : ℝ) / Real.sqrt (minPosGramEigenvalue fL γ) * ‖fL ℓ‖ * M_2 := by
          rw [Real.sqrt_inv, div_eq_mul_inv]; ring
  rw [sub_bfReconstruct_eq]
  have htri :
      ‖(fH ℓ - fL ℓ) + (∑ k : γ, projCoeffs fL γ ℓ k • (fL k - fH k)) +
          (fL ℓ - lfProjection fL γ ℓ)‖ ≤
        ‖fH ℓ - fL ℓ‖ + ‖∑ k : γ, projCoeffs fL γ ℓ k • (fL k - fH k)‖ +
          ‖fL ℓ - lfProjection fL γ ℓ‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith

/-- Uniform greedy-constant pointwise bi-fidelity error bound under the unsquared residual norm
threshold `γ = pivotedCholeskyNormNodes fL M δ` (`N ≤ M`, `0 ≤ δ`):
`|fH ℓ i - bfReconstruct fL fH γ ℓ i| ≤ 2 ^ |γ| * max_m |fH m i - fL m i| + δ`. -/
theorem bfPointwise_error_le_cholesky [NeZero N]
    (fL fH : Fin N → EuclideanSpace ℝ (Fin N_x)) {M : ℕ} {δ : ℝ}
    (hNM : N ≤ M) (hδ : 0 ≤ δ) (ℓ : Fin N) (i : Fin N_x) :
    let γ := pivotedCholeskyNormNodes fL M δ
    |fH ℓ i - bfReconstruct fL fH γ ℓ i| ≤
      (2 : ℝ) ^ γ.card *
        (Finset.univ.sup' Finset.univ_nonempty fun m ↦ |fH m i - fL m i|) + δ := by
  dsimp only
  set γ := pivotedCholeskyNormNodes fL M δ
  set M_i := Finset.univ.sup' Finset.univ_nonempty fun m ↦ |fH m i - fL m i|
  have hM_nonneg : 0 ≤ M_i :=
    (abs_nonneg _).trans (Finset.le_sup' (fun m ↦ |fH m i - fL m i|) (Finset.mem_univ ℓ))
  have h1 : |fH ℓ i - fL ℓ i| ≤ M_i :=
    Finset.le_sup' (fun m ↦ |fH m i - fL m i|) (Finset.mem_univ ℓ)
  have hsum_c : (∑ k : γ, |projCoeffs fL γ ℓ k|) ≤ (2 : ℝ) ^ γ.card - 1 :=
    sum_abs_projCoeffs_pivotedCholesky_le fL M (δ ^ 2) ℓ
  have h2 : |∑ k : γ, projCoeffs fL γ ℓ k * (fL k i - fH k i)| ≤
      ((2 : ℝ) ^ γ.card - 1) * M_i := by
    calc
      |∑ k : γ, projCoeffs fL γ ℓ k * (fL k i - fH k i)|
        ≤ ∑ k : γ, |projCoeffs fL γ ℓ k| * |fL k i - fH k i| :=
          (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp [abs_mul])
      _ ≤ ∑ k : γ, |projCoeffs fL γ ℓ k| * M_i := by
          refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [abs_sub_comm]
          exact Finset.le_sup' (fun m ↦ |fH m i - fL m i|) (Finset.mem_univ k.1)
      _ = (∑ k : γ, |projCoeffs fL γ ℓ k|) * M_i := (Finset.sum_mul _ _ _).symm
      _ ≤ ((2 : ℝ) ^ γ.card - 1) * M_i := mul_le_mul_of_nonneg_right hsum_c hM_nonneg
  have h3 := abs_sub_lfProjection_pivotedCholeskyNormNodes_le fL hNM hδ ℓ i
  rw [sub_bfReconstruct_apply_eq]
  have htri :
      |(fH ℓ i - fL ℓ i) + (∑ k : γ, projCoeffs fL γ ℓ k * (fL k i - fH k i)) +
          (fL ℓ i - lfProjection fL γ ℓ i)| ≤
        |fH ℓ i - fL ℓ i| + |∑ k : γ, projCoeffs fL γ ℓ k * (fL k i - fH k i)| +
          |fL ℓ i - lfProjection fL γ ℓ i| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith

/-- Sharp `√N_x`-free spatial `ℓ²` bi-fidelity error bound under
`γ = pivotedCholeskyNormNodes fL M δ` (`N ≤ M`, `0 ≤ δ`):
`‖fH ℓ - bfReconstruct fL fH γ ℓ‖ ≤ 2 ^ |γ| * max_m ‖fH m - fL m‖ + δ`. -/
theorem bfL2_error_le_cholesky [NeZero N]
    (fL fH : Fin N → EuclideanSpace ℝ (Fin N_x)) {M : ℕ} {δ : ℝ}
    (hNM : N ≤ M) (hδ : 0 ≤ δ) (ℓ : Fin N) :
    let γ := pivotedCholeskyNormNodes fL M δ
    ‖fH ℓ - bfReconstruct fL fH γ ℓ‖ ≤
      (2 : ℝ) ^ γ.card *
        (Finset.univ.sup' Finset.univ_nonempty fun m ↦ ‖fH m - fL m‖) + δ := by
  dsimp only
  set γ := pivotedCholeskyNormNodes fL M δ
  set M_2 := Finset.univ.sup' Finset.univ_nonempty fun m ↦ ‖fH m - fL m‖
  have hM_nonneg : 0 ≤ M_2 :=
    (norm_nonneg _).trans (Finset.le_sup' (fun m ↦ ‖fH m - fL m‖) (Finset.mem_univ ℓ))
  have h1 : ‖fH ℓ - fL ℓ‖ ≤ M_2 :=
    Finset.le_sup' (fun m ↦ ‖fH m - fL m‖) (Finset.mem_univ ℓ)
  have hsum_c : (∑ k : γ, |projCoeffs fL γ ℓ k|) ≤ (2 : ℝ) ^ γ.card - 1 :=
    sum_abs_projCoeffs_pivotedCholesky_le fL M (δ ^ 2) ℓ
  have h2 : ‖∑ k : γ, projCoeffs fL γ ℓ k • (fL k - fH k)‖ ≤
      ((2 : ℝ) ^ γ.card - 1) * M_2 := by
    calc
      ‖∑ k : γ, projCoeffs fL γ ℓ k • (fL k - fH k)‖
        ≤ ∑ k : γ, |projCoeffs fL γ ℓ k| * ‖fL k - fH k‖ :=
          (norm_sum_le _ _).trans_eq (by simp [norm_smul])
      _ ≤ ∑ k : γ, |projCoeffs fL γ ℓ k| * M_2 := by
          refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [norm_sub_rev]
          exact Finset.le_sup' (fun m ↦ ‖fH m - fL m‖) (Finset.mem_univ k.1)
      _ = (∑ k : γ, |projCoeffs fL γ ℓ k|) * M_2 := (Finset.sum_mul _ _ _).symm
      _ ≤ ((2 : ℝ) ^ γ.card - 1) * M_2 := mul_le_mul_of_nonneg_right hsum_c hM_nonneg
  have h3 := norm_sub_lfProjection_pivotedCholeskyNormNodes_le fL hNM hδ ℓ
  rw [sub_bfReconstruct_eq]
  have htri :
      ‖(fH ℓ - fL ℓ) + (∑ k : γ, projCoeffs fL γ ℓ k • (fL k - fH k)) +
          (fL ℓ - lfProjection fL γ ℓ)‖ ≤
        ‖fH ℓ - fL ℓ‖ + ‖∑ k : γ, projCoeffs fL γ ℓ k • (fL k - fH k)‖ +
          ‖fL ℓ - lfProjection fL γ ℓ‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith

/-- Spatial `ℓ²` bi-fidelity error bound with explicit `√N_x` factor under `1 ≤ N_x`, matching the
stated form in `arXiv:2507.19945v1`:
`‖fH ℓ - bfReconstruct fL fH γ ℓ‖ ≤ √N_x * (2 ^ |γ| * max_m ‖fH m - fL m‖ + δ)`. -/
theorem bfL2_error_le_cholesky_sqrt_dim [NeZero N]
    (fL fH : Fin N → EuclideanSpace ℝ (Fin N_x)) {M : ℕ} {δ : ℝ}
    (hNM : N ≤ M) (hδ : 0 ≤ δ) (hNx : 1 ≤ N_x) (ℓ : Fin N) :
    let γ := pivotedCholeskyNormNodes fL M δ
    ‖fH ℓ - bfReconstruct fL fH γ ℓ‖ ≤
      Real.sqrt (N_x : ℝ) * ((2 : ℝ) ^ γ.card *
        (Finset.univ.sup' Finset.univ_nonempty fun m ↦ ‖fH m - fL m‖) + δ) := by
  have h1 : (1 : ℝ) ≤ Real.sqrt (N_x : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hNx)
  have hrhs_nonneg : 0 ≤ (2 : ℝ) ^ (pivotedCholeskyNormNodes fL M δ).card *
      (Finset.univ.sup' Finset.univ_nonempty fun m ↦ ‖fH m - fL m‖) + δ := by
    refine add_nonneg (mul_nonneg (by positivity) ?_) hδ
    exact (norm_nonneg _).trans (Finset.le_sup' (fun m ↦ ‖fH m - fL m‖) (Finset.mem_univ ℓ))
  calc
    ‖fH ℓ - bfReconstruct fL fH (pivotedCholeskyNormNodes fL M δ) ℓ‖
      ≤ 1 * ((2 : ℝ) ^ (pivotedCholeskyNormNodes fL M δ).card *
          (Finset.univ.sup' Finset.univ_nonempty fun m ↦ ‖fH m - fL m‖) + δ) := by
          simpa using bfL2_error_le_cholesky fL fH hNM hδ ℓ
    _ ≤ Real.sqrt (N_x : ℝ) * ((2 : ℝ) ^ (pivotedCholeskyNormNodes fL M δ).card *
          (Finset.univ.sup' Finset.univ_nonempty fun m ↦ ‖fH m - fL m‖) + δ) :=
        mul_le_mul_of_nonneg_right h1 hrhs_nonneg

/-- Pointwise bi-fidelity error bound under the literal Algorithm 3.2 squared-residual threshold
`γ = pivotedCholeskyNodes fL M δ` (`N ≤ M`, `0 ≤ δ`), giving `+ √δ`. -/
theorem bfPointwise_error_le_cholesky_sqrt [NeZero N]
    (fL fH : Fin N → EuclideanSpace ℝ (Fin N_x)) {M : ℕ} {δ : ℝ}
    (hNM : N ≤ M) (hδ : 0 ≤ δ) (ℓ : Fin N) (i : Fin N_x) :
    let γ := pivotedCholeskyNodes fL M δ
    |fH ℓ i - bfReconstruct fL fH γ ℓ i| ≤
      (2 : ℝ) ^ γ.card *
        (Finset.univ.sup' Finset.univ_nonempty fun m ↦ |fH m i - fL m i|) + Real.sqrt δ := by
  have h := bfPointwise_error_le_cholesky fL fH hNM (Real.sqrt_nonneg δ) ℓ i
  simpa [pivotedCholeskyNormNodes, Real.sq_sqrt hδ] using h

/-- Spatial `ℓ²` bi-fidelity error bound under the literal Algorithm 3.2 squared-residual threshold
`γ = pivotedCholeskyNodes fL M δ` (`N ≤ M`, `0 ≤ δ`), giving `+ √δ`. -/
theorem bfL2_error_le_cholesky_sqrt [NeZero N]
    (fL fH : Fin N → EuclideanSpace ℝ (Fin N_x)) {M : ℕ} {δ : ℝ}
    (hNM : N ≤ M) (hδ : 0 ≤ δ) (ℓ : Fin N) :
    let γ := pivotedCholeskyNodes fL M δ
    ‖fH ℓ - bfReconstruct fL fH γ ℓ‖ ≤
      (2 : ℝ) ^ γ.card *
        (Finset.univ.sup' Finset.univ_nonempty fun m ↦ ‖fH m - fL m‖) + Real.sqrt δ := by
  have h := bfL2_error_le_cholesky fL fH hNM (Real.sqrt_nonneg δ) ℓ
  simpa [pivotedCholeskyNormNodes, Real.sq_sqrt hδ] using h

private lemma choleskyStepAt_perm_eq {N N_x : ℕ} (fL : Fin N → EuclideanSpace ℝ (Fin N_x))
    (δ : ℝ) (s : ℕ) (hs : s < N) (st : CholeskyState N) (p : Fin N)
    (hnot : ¬ ((choleskyTail N s).sup' (choleskyTail_nonempty hs) st.weights < δ ∨
      (choleskyTail N s).sup' (choleskyTail_nonempty hs) st.weights ≤ 0))
    (hpiv : ((choleskyTail N s).filter fun ℓ ↦
      st.weights ℓ = (choleskyTail N s).sup' (choleskyTail_nonempty hs) st.weights).min'
        (choleskyMaxSet_nonempty hs st.weights) = p) :
    (choleskyStepAt fL δ s hs st).perm = st.perm * Equiv.swap ⟨s, hs⟩ p ∧
    (choleskyStepAt fL δ s hs st).count = s + 1 ∧
    ∀ ℓ : Fin N, s < (ℓ : ℕ) →
      (choleskyStepAt fL δ s hs st).weights ℓ =
        st.weights (Equiv.swap ⟨s, hs⟩ p ℓ) -
          ((inner ℝ (fL ((st.perm * Equiv.swap ⟨s, hs⟩ p) ℓ))
              (fL ((st.perm * Equiv.swap ⟨s, hs⟩ p) ⟨s, hs⟩)) -
              ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < s),
                st.factor (Equiv.swap ⟨s, hs⟩ p ℓ) j *
                  st.factor (Equiv.swap ⟨s, hs⟩ p ⟨s, hs⟩) j) /
            Real.sqrt (st.weights (Equiv.swap ⟨s, hs⟩ p ⟨s, hs⟩))) ^ 2 := by
  unfold choleskyStepAt
  dsimp only
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
  dsimp only
  rw [hpiv]
  refine ⟨rfl, rfl, fun ℓ hℓ ↦ ite_eq_left_iff.mpr fun h ↦ absurd hℓ h⟩

/-- Erratum counterexample (discrepancy between Algorithm 3.2 squared residual `w_ℓ < δ` and Eq.
(4.2) residual norm `‖f̃_ℓ‖ ≤ δ`): for `ε ∈ (0, 1)`, taking `N = N_x = M = 2`, strictly positive
vectors `fL ε 0 = (1, 1)` and `fL ε 1 = (1 + √ε / 2, 1 - √ε / 2)`, `fH = fL`, and `δ = ε / 2 < ε`,
no uniform constant `C` satisfies the linear-in-`δ` bound `C * max_m |fH m i - fL m i| + δ`. -/
theorem not_exists_linear_delta_bound_literal_cholesky :
    let fL : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 2) := fun ε k ↦
      match k with
      | ⟨0, _⟩ => WithLp.toLp 2 ![1, 1]
      | ⟨1, _⟩ => WithLp.toLp 2 ![1 + Real.sqrt ε / 2, 1 - Real.sqrt ε / 2]
    ¬ ∃ C : ℝ, ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      (∀ k i, 0 < fL ε k i) ∧
      ∀ ℓ i,
        |fL ε ℓ i - bfReconstruct (fL ε) (fL ε)
          (pivotedCholeskyNodes (fL ε) 2 (ε / 2)) ℓ i| ≤
          C * (Finset.univ.sup' Finset.univ_nonempty fun m ↦ |fL ε m i - fL ε m i|) + ε / 2 := by
  intro fL ⟨C, hC⟩
  let ε : ℝ := 1 / 4
  have hε_mem : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [ε], by norm_num [ε]⟩
  have hsqrt_eps : Real.sqrt ε = 1 / 2 := by
    rw [show ε = (1 / 2 : ℝ) ^ 2 by norm_num [ε], Real.sqrt_sq (by norm_num)]
  have hbound := (hC ε hε_mem).2 0 0
  have hsup0 : (Finset.univ.sup' Finset.univ_nonempty
      fun m : Fin 2 ↦ |fL ε m 0 - fL ε m 0|) = 0 := by simp [sub_self]
  rw [hsup0, mul_zero, zero_add] at hbound
  have h0_val : ‖fL ε 0‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [fL, Fin.sum_univ_two]
    norm_num
  have h1_val : ‖fL ε 1‖ ^ 2 = 17 / 8 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [fL, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
      sq_abs]
    rw [hsqrt_eps]; norm_num
  have h01 : inner ℝ (fL ε 0) (fL ε 1) = 2 := by
    simp only [fL, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
    rw [hsqrt_eps]; norm_num
  let δ : ℝ := ε / 2
  have hδ_eq : δ = 1 / 8 := by norm_num [δ, ε]
  let st0 := choleskyInit (fL ε)
  have hw0 : st0.weights 0 = 2 := h0_val
  have hw1 : st0.weights 1 = 17 / 8 := h1_val
  have hsup_0 : (choleskyTail 2 0).sup' (choleskyTail_nonempty (s := 0) (by decide))
      st0.weights = 17 / 8 := by
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro ℓ _
      fin_cases ℓ
      · change st0.weights 0 ≤ 17 / 8; rw [hw0]; norm_num
      · change st0.weights 1 ≤ 17 / 8; rw [hw1]
    · have hle := Finset.le_sup' st0.weights (by decide : (1 : Fin 2) ∈ choleskyTail 2 0)
      rw [hw1] at hle
      exact hle
  have hmax0 : (choleskyTail 2 0).filter (fun ℓ ↦ st0.weights ℓ = 17 / 8) = {1} := by
    ext ℓ; fin_cases ℓ <;> simp [choleskyTail, hw0, hw1]; norm_num
  have hnot1 : ¬ ((choleskyTail 2 0).sup' (choleskyTail_nonempty (s := 0) (by decide))
      st0.weights < δ ∨ (choleskyTail 2 0).sup' (choleskyTail_nonempty (s := 0) (by decide))
      st0.weights ≤ 0) := by
    rw [hsup_0]; norm_num [hδ_eq]
  have hpiv : ((choleskyTail 2 0).filter (fun ℓ ↦ st0.weights ℓ =
      (choleskyTail 2 0).sup' (choleskyTail_nonempty (s := 0) (by decide)) st0.weights)).min'
      (choleskyMaxSet_nonempty (by decide) st0.weights) = 1 := by
    have hmax' : (choleskyTail 2 0).filter (fun ℓ ↦ st0.weights ℓ =
        (choleskyTail 2 0).sup' (choleskyTail_nonempty (s := 0) (by decide)) st0.weights) =
        {1} := by
      simpa [hsup_0] using hmax0
    rw [Finset.min'_eq_iff]
    refine ⟨?_, fun b hb ↦ ?_⟩
    · rw [hmax']; exact Finset.mem_singleton_self 1
    · rw [hmax', Finset.mem_singleton] at hb; rw [hb]
  obtain ⟨hst1_perm, hst1_count, hst1_w⟩ :=
    choleskyStepAt_perm_eq (fL ε) δ 0 (by decide) st0 1 hnot1 hpiv
  have hst1_perm' : (choleskyStepAt (fL ε) δ 0 (by decide) st0).perm = Equiv.swap 0 1 := by
    rw [hst1_perm]; simp [st0, choleskyInit]; rfl
  have hst1_w1 : (choleskyStepAt (fL ε) δ 0 (by decide) st0).weights 1 = 2 / 17 := by
    rw [hst1_w 1 (by decide)]
    have hprev : (Finset.univ.filter fun j : Fin 2 ↦ (j : ℕ) < 0) = ∅ := by decide
    have hsw0 : Equiv.swap (⟨0, by decide⟩ : Fin 2) 1 ⟨0, by decide⟩ = 1 :=
      Equiv.swap_apply_left (0 : Fin 2) 1
    have hsw1 : Equiv.swap (⟨0, by decide⟩ : Fin 2) 1 1 = 0 :=
      Equiv.swap_apply_right (0 : Fin 2) 1
    have hp0 : (st0.perm * Equiv.swap (⟨0, by decide⟩ : Fin 2) 1) ⟨0, by decide⟩ = 1 := by
      simp [st0, choleskyInit]
    have hp1 : (st0.perm * Equiv.swap (⟨0, by decide⟩ : Fin 2) 1) 1 = 0 := by
      simp [st0, choleskyInit]
    rw [hprev, Finset.sum_empty, sub_zero, hsw0, hsw1, hp0, hp1, hw0, hw1, h01, div_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  let st1 := choleskyStepAt (fL ε) δ 0 (by decide) st0
  have hstep2 : pivotedCholeskyRun (fL ε) 2 δ = st1 := by
    change (let st := st1
      if st.count = 1 then choleskyStepAt (fL ε) δ 1 (by decide) st else st) = st1
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hst1_count h)]
    unfold choleskyStepAt
    have htail1 : choleskyTail 2 1 = {1} := by decide
    refine ite_eq_left_iff.mpr fun h ↦ absurd ?_ h
    left
    rw [Finset.sup'_lt_iff]
    intro ℓ hℓ
    have hℓ1 : ℓ = 1 := by simp only [htail1, Finset.mem_singleton] at hℓ; exact hℓ
    rw [hℓ1, hst1_w1, hδ_eq]
    norm_num
  have hnodes : pivotedCholeskyNodes (fL ε) 2 δ = {1} := by
    unfold pivotedCholeskyNodes
    dsimp only
    rw [hstep2, hst1_count, hst1_perm']
    decide
  rw [show ε / 2 = δ from rfl, hnodes] at hbound
  have hproj_val : bfReconstruct (fL ε) (fL ε) {1} 0 0 =
      (16 / 17 : ℝ) * (5 / 4) := by
    rw [bfReconstruct_self, lfProjection_eq_starProjection]
    have hspan_one : Submodule.span ℝ (fL ε '' (({1} : Finset (Fin 2)) : Set (Fin 2))) =
        ℝ ∙ fL ε 1 := by simp
    rw [hspan_one, Submodule.starProjection_singleton]
    have hinner : inner ℝ (fL ε 1) (fL ε 0) = 2 := by rw [real_inner_comm, h01]
    have hf1_0 : fL ε 1 0 = 5 / 4 := by
      simp [fL, hsqrt_eps]; norm_num
    simp [hinner, h1_val, hf1_0]
    norm_num
  have hf0_0 : fL ε 0 0 = 1 := by simp [fL]
  rw [hproj_val, hf0_0, hδ_eq] at hbound
  norm_num at hbound

end ErrorAnalysis

end Papers.arxiv_2507_19945
