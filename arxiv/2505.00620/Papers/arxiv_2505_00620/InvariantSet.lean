module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erdenebayar Bayarmagnai, Fatemeh Mohammadi,
   Rémi Prébet, "Beyond Affine Loops: A Geometric Approach to Program Synthesis",
   arXiv:2505.00620 (v1), https://arxiv.org/abs/2505.00620v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2505_00620.Defs

import Mathlib.Analysis.Real.Sqrt
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Stabilization of Iterated Preimages and Symbolic Computation of Invariant Sets

This module formalizes the stabilization theorem for descending chains of iterated polynomial
preimages of affine algebraic varieties, the symbolic iterative radical-membership procedure
for computing forward-invariant sets $S_{(F, X)}$, and the worked planar quadratic example from
Section 2 of Bayarmagnai, Mohammadi, and Prébet (`arXiv:2505.00620v1`).

## Main declarations

- `Papers.arxiv_2505_00620.iterPreimage_eq_of_stabilize` and
  `Papers.arxiv_2505_00620.iterPreimage_eq_invariantSet_of_stabilize`: stabilization of all
  subsequent preimage intersections $X_m$ and equality $X_N = S_{(F, X)}$ once $X_N = X_{N+1}$.
- `Papers.arxiv_2505_00620.iterBind₁` and `Papers.arxiv_2505_00620.pullbackIdealSeq`:
  iterated polynomial substitution algebra endomorphisms and the ascending chain of pullback
  ideals defining $X_m$.
- `Papers.arxiv_2505_00620.exists_iterPreimage_stabilize`,
  `Papers.arxiv_2505_00620.stabilization_of_algebraicVariety`, and
  `Papers.arxiv_2505_00620.isAlgebraicVariety_invariantSet`: Noetherian stabilization of $X_m$
  and proof that $S_{(F, X)}$ is an affine algebraic variety whenever $X$ is an algebraic variety
  and $F$ is a polynomial map.
- `Papers.arxiv_2505_00620.composeSeq`, `Papers.arxiv_2505_00620.inRadical`,
  `Papers.arxiv_2505_00620.invariantSetState`, `Papers.arxiv_2505_00620.invariantSetSteps`,
  `Papers.arxiv_2505_00620.invariantSetAlg`, and
  `Papers.arxiv_2505_00620.zeroLocus_invariantSetAlg`: formalization, termination, and
  Nullstellensatz correctness of the iterative invariant-set algorithm.
- `Papers.arxiv_2505_00620.ex2F`, `Papers.arxiv_2505_00620.ex2g`,
  `Papers.arxiv_2505_00620.ex2_invariantSetAlg_eq`, and
  `Papers.arxiv_2505_00620.ex2_invariantSet_eq`: complete trace and complex zero-locus
  identification for the planar quadratic example.

## Source correspondence

- `arXiv.tex`, lines 315–321 (`\label{prop:stabilization}`, `arXiv:2505.00620v1`):
  `iterPreimage_eq_of_stabilize`, `iterPreimage_eq_invariantSet_of_stabilize`,
  `exists_iterPreimage_stabilize`, `stabilization_of_algebraicVariety`,
  `stabilization_of_algebraicVariety_complex`, and `isAlgebraicVariety_invariantSet`.
- `arXiv.tex`, lines 323–348: `composeSeq`, `inRadical`, `invariantSetState`,
  `invariantSetAlg_terminates`, `invariantSetSteps`, `invariantSetAlg`, `invariantSetAlgQ`,
  `zeroLocus_invariantSetAlg`, and `zeroLocus_invariantSetAlgQ`.
- `arXiv.tex`, lines 350–363 (`arXiv:2505.00620v1`): `ex2F`, `ex2g`, `ex2_compose_step1`,
  `ex2_printed_compose_discrepancy`, `ex2_inRadical_step1_false`, `ex2_compose_step2`,
  `ex2_zeroLocus_step1_eq_singleton_zero`, `ex2_inRadical_step2_true`, `ex2_invariantSetAlg_eq`,
  and `ex2_invariantSet_eq`.

## Formalization Notes

- In `arXiv.tex`, line 353 (`arXiv:2505.00620v1`), the intermediate display for
  $\mathsf{Compose}(g, F)$ with $g = x_1^2 - x_2^2 + x_1 x_2$ and
  $F(x_1, x_2) = (2x_1 - 3x_2, x_1 + x_2)$ is printed as $5x_1^2 - 15x_2 x_2 + 5x_2^2$ instead
  of $5x_1^2 - 15x_1 x_2 + 5x_2^2$ (demonstrated at $(1, -1)$ in
  `ex2_printed_compose_discrepancy`). The subsequent composition $-5x_1^2 - 35x_1 x_2 + 95x_2^2$
  on line 358 and the final conclusion on line 362 already use the genuine polynomial
  $5x_1^2 - 15x_1 x_2 + 5x_2^2$. In addition, line 359 writes $\mathsf{InRadical}(\widetilde{g}, F)$
  in prose for the loop guard check $\mathsf{InRadical}(\widetilde{g}, S)$.
-/

public section

namespace Papers.arxiv_2505_00620

noncomputable section

/-! ### Stabilization of iterated preimages and pullback ideals -/

section SetStabilization

variable {α : Type*}

/-- If the $N$-th and $(N+1)$-th iterated preimage intersections of `X` under `F` coincide, then
all subsequent iterated preimage intersections `iterPreimage F X m` for `m ≥ N` remain equal to
`iterPreimage F X N`. -/
theorem iterPreimage_eq_of_stabilize {F : α → α} {X : Set α} {N : ℕ}
    (hN : iterPreimage F X N = iterPreimage F X (N + 1)) {m : ℕ} (hm : N ≤ m) :
    iterPreimage F X m = iterPreimage F X N := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ k _ ih =>
    rw [iterPreimage_succ_eq_inter_preimage, ih, ← iterPreimage_succ_eq_inter_preimage, hN.symm]

/-- Whenever `iterPreimage F X N = iterPreimage F X (N + 1)`, the finite preimage intersection at
step `N` already equals the full forward-invariant set `invariantSet F X`. -/
theorem iterPreimage_eq_invariantSet_of_stabilize {F : α → α} {X : Set α} {N : ℕ}
    (hN : iterPreimage F X N = iterPreimage F X (N + 1)) :
    iterPreimage F X N = invariantSet F X := by
  rw [invariantSet_eq_iInter_iterPreimage]
  refine Set.Subset.antisymm (Set.subset_iInter fun m ↦ ?_) (Set.iInter_subset _ N)
  rcases le_total m N with hmN | hNm
  · exact iterPreimage_antitone F X hmN
  · rw [iterPreimage_eq_of_stabilize hN hNm]

end SetStabilization

section PullbackIdeals

variable {k σ : Type*} [CommSemiring k]

/-- The $j$-fold iterated polynomial substitution endomorphism `p ↦ p(F^{(j)}(x))` on
`MvPolynomial σ k`, packaged as a `k`-algebra endomorphism. -/
def iterBind₁ (F : σ → MvPolynomial σ k) : ℕ → MvPolynomial σ k →ₐ[k] MvPolynomial σ k
  | 0 => AlgHom.id k (MvPolynomial σ k)
  | j + 1 => (MvPolynomial.bind₁ F).comp (iterBind₁ F j)

/-- At step `0`, `iterBind₁ F 0` is the identity `k`-algebra endomorphism. -/
@[simp]
theorem iterBind₁_zero (F : σ → MvPolynomial σ k) :
    iterBind₁ F 0 = AlgHom.id k (MvPolynomial σ k) := by
  rfl

/-- At step `j + 1`, `iterBind₁ F (j + 1)` composes `MvPolynomial.bind₁ F` after `iterBind₁ F j`.
-/
@[simp]
theorem iterBind₁_succ (F : σ → MvPolynomial σ k) (j : ℕ) :
    iterBind₁ F (j + 1) = (MvPolynomial.bind₁ F).comp (iterBind₁ F j) := by
  rfl

/-- Evaluating `iterBind₁ F j` on a polynomial `p` coincides with the $j$-th iterate of
`MvPolynomial.bind₁ F`. -/
theorem iterBind₁_apply (F : σ → MvPolynomial σ k) (j : ℕ) (p : MvPolynomial σ k) :
    iterBind₁ F j p = ((MvPolynomial.bind₁ F)^[j]) p := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iterBind₁_succ, AlgHom.comp_apply, ih, Function.iterate_succ_apply']

/-- Evaluating `iterBind₁ F j p` at a point `x : σ → K` coincides with evaluating `p` at the
$j$-th iterate `((polyEvalMap K F)^[j]) x`. -/
theorem aeval_iterBind₁ {K : Type*} [CommSemiring K] [Algebra k K]
    (F : σ → MvPolynomial σ k) (j : ℕ) (x : σ → K) (p : MvPolynomial σ k) :
    MvPolynomial.aeval x (iterBind₁ F j p) =
      MvPolynomial.aeval (((polyEvalMap K F)^[j]) x) p := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [iterBind₁_succ, AlgHom.comp_apply, MvPolynomial.aeval_bind₁, ← polyEvalMap_def, ih,
      Function.iterate_succ_apply]

/-- The ascending sequence of ideals $\bigsqcup_{j \le m} \langle F^{*(j)}(I) \rangle$ in
`MvPolynomial σ k` whose zero loci define the iterated preimage intersections $X_m$. -/
def pullbackIdealSeq (F : σ → MvPolynomial σ k) (I : Ideal (MvPolynomial σ k)) (m : ℕ) :
    Ideal (MvPolynomial σ k) :=
  ⨆ j ≤ m, Ideal.map (iterBind₁ F j) I

/-- Unfolded characterization of `pullbackIdealSeq`. -/
theorem pullbackIdealSeq_def (F : σ → MvPolynomial σ k) (I : Ideal (MvPolynomial σ k)) (m : ℕ) :
    pullbackIdealSeq F I m = ⨆ j ≤ m, Ideal.map (iterBind₁ F j) I := by
  rfl

/-- At `m = 0`, `pullbackIdealSeq F I 0` coincides with the original ideal `I`. -/
@[simp]
theorem pullbackIdealSeq_zero (F : σ → MvPolynomial σ k) (I : Ideal (MvPolynomial σ k)) :
    pullbackIdealSeq F I 0 = I := by
  simp [pullbackIdealSeq]

private lemma biSup_le_succ {α : Type*} [CompleteLattice α] (f : ℕ → α) (m : ℕ) :
    (⨆ j ≤ m + 1, f j) = (⨆ j ≤ m, f j) ⊔ f (m + 1) := by
  apply le_antisymm
  · refine iSup₂_le fun j hj ↦ ?_
    rcases Nat.of_le_succ hj with hle | rfl
    · exact le_sup_of_le_left (le_iSup₂_of_le j hle le_rfl)
    · exact le_sup_right
  · refine sup_le (iSup₂_le fun j hj ↦ ?_) (le_iSup₂_of_le (m + 1) le_rfl le_rfl)
    exact le_iSup₂_of_le j (Nat.le_succ_of_le hj) le_rfl

/-- One-step recurrence for `pullbackIdealSeq`. -/
theorem pullbackIdealSeq_succ (F : σ → MvPolynomial σ k) (I : Ideal (MvPolynomial σ k)) (m : ℕ) :
    pullbackIdealSeq F I (m + 1) = pullbackIdealSeq F I m ⊔ Ideal.map (iterBind₁ F (m + 1)) I :=
  biSup_le_succ (fun j ↦ Ideal.map (iterBind₁ F j) I) m

/-- The sequence `pullbackIdealSeq F I` of pullback ideals is monotone in the step bound `m`. -/
theorem pullbackIdealSeq_monotone (F : σ → MvPolynomial σ k) (I : Ideal (MvPolynomial σ k)) :
    Monotone (pullbackIdealSeq F I) :=
  fun _ _ hle ↦ biSup_mono fun _ hj ↦ hj.trans hle

end PullbackIdeals

section VarietyStabilization

private lemma zeroLocus_map_iterBind₁ {k K σ : Type*} [Field k] [Field K] [Algebra k K]
    (F : σ → MvPolynomial σ k) (I : Ideal (MvPolynomial σ k)) (j : ℕ) :
    MvPolynomial.zeroLocus K (Ideal.map (iterBind₁ F j) I) =
      ((polyEvalMap K F)^[j]) ⁻¹' MvPolynomial.zeroLocus K I := by
  ext x
  rw [← Set.singleton_subset_iff, MvPolynomial.le_zeroLocus_iff_le_vanishingIdeal,
    Ideal.map_le_iff_le_comap]
  refine ⟨fun h p hp ↦ ?_, fun h p hp ↦ ?_⟩
  · simpa only [Ideal.mem_comap, MvPolynomial.mem_vanishingIdeal_singleton_iff,
      aeval_iterBind₁] using h hp
  · simpa only [Ideal.mem_comap, MvPolynomial.mem_vanishingIdeal_singleton_iff,
      aeval_iterBind₁] using h p hp

/-- The `K`-zero locus of `pullbackIdealSeq F I m` equals the $m$-step preimage intersection
`iterPreimage (polyEvalMap K F) (MvPolynomial.zeroLocus K I) m`. -/
theorem zeroLocus_pullbackIdealSeq (K : Type*) {k σ : Type*} [Field k] [Field K] [Algebra k K]
    (F : σ → MvPolynomial σ k) (I : Ideal (MvPolynomial σ k)) (m : ℕ) :
    MvPolynomial.zeroLocus K (pullbackIdealSeq F I m) =
      iterPreimage (polyEvalMap K F) (MvPolynomial.zeroLocus K I) m := by
  rw [pullbackIdealSeq_def, iterPreimage_def, MvPolynomial.zeroLocus_iSup]
  simp_rw [MvPolynomial.zeroLocus_iSup, zeroLocus_map_iterBind₁]

/-- Over any field `K` in finitely many variables `σ`, the descending chain of iterated polynomial
preimages of `MvPolynomial.zeroLocus K I` under `polyEvalMap K F` stabilizes at some finite step
`N`. -/
theorem exists_iterPreimage_stabilize (K : Type*) {k σ : Type*} [Field k] [Field K] [Algebra k K]
    [Finite σ] (F : σ → MvPolynomial σ k) (I : Ideal (MvPolynomial σ k)) :
    ∃ N : ℕ,
      iterPreimage (polyEvalMap K F) (MvPolynomial.zeroLocus K I) N =
        iterPreimage (polyEvalMap K F) (MvPolynomial.zeroLocus K I) (N + 1) := by
  have hnoeth : IsNoetherian (MvPolynomial σ k) (MvPolynomial σ k) := inferInstance
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.mpr hnoeth
    ⟨pullbackIdealSeq F I, pullbackIdealSeq_monotone F I⟩
  refine ⟨N, ?_⟩
  rw [← zeroLocus_pullbackIdealSeq, ← zeroLocus_pullbackIdealSeq]
  exact congrArg (MvPolynomial.zeroLocus K) (hN (N + 1) (Nat.le_succ N))

/-- For any affine algebraic variety `X ⊆ (σ → K)` and polynomial self-map `Φ : (σ → K) → (σ → K)`
in finitely many variables over a field `K`, there exists an index `N : ℕ` with
`iterPreimage Φ X N = iterPreimage Φ X (N + 1)`, and for every such index `N` one has
`iterPreimage Φ X N = invariantSet Φ X`. -/
theorem stabilization_of_algebraicVariety {K σ : Type*} [Field K] [Finite σ]
    {X : Set (σ → K)} {Φ : (σ → K) → (σ → K)}
    (hX : IsAlgebraicVariety X) (hΦ : IsPolynomialMap Φ) :
    (∃ N : ℕ, iterPreimage Φ X N = iterPreimage Φ X (N + 1)) ∧
      ∀ N : ℕ, iterPreimage Φ X N = iterPreimage Φ X (N + 1) →
        iterPreimage Φ X N = invariantSet Φ X := by
  rw [isAlgebraicVariety_def] at hX
  rw [isPolynomialMap_def] at hΦ
  obtain ⟨I, rfl⟩ := hX
  obtain ⟨F, rfl⟩ := hΦ
  exact ⟨exists_iterPreimage_stabilize K F I,
    fun _ hN ↦ iterPreimage_eq_invariantSet_of_stabilize hN⟩

/-- Specialization of `stabilization_of_algebraicVariety` to affine complex space `Fin n → ℂ`. -/
theorem stabilization_of_algebraicVariety_complex {n : ℕ}
    {X : Set (Fin n → ℂ)} {F : (Fin n → ℂ) → (Fin n → ℂ)}
    (hX : IsAlgebraicVariety X) (hF : IsPolynomialMap F) :
    (∃ N : ℕ, iterPreimage F X N = iterPreimage F X (N + 1)) ∧
      ∀ N : ℕ, iterPreimage F X N = iterPreimage F X (N + 1) →
        iterPreimage F X N = invariantSet F X :=
  stabilization_of_algebraicVariety hX hF

/-- The forward-invariant set `invariantSet Φ X` of an affine algebraic variety `X` under a
polynomial self-map `Φ` in finitely many variables over a field `K` is again an affine algebraic
variety. -/
theorem isAlgebraicVariety_invariantSet {K σ : Type*} [Field K] [Finite σ]
    {X : Set (σ → K)} {Φ : (σ → K) → (σ → K)}
    (hX : IsAlgebraicVariety X) (hΦ : IsPolynomialMap Φ) :
    IsAlgebraicVariety (invariantSet Φ X) := by
  rw [isAlgebraicVariety_def] at hX
  rw [isPolynomialMap_def] at hΦ
  obtain ⟨I, rfl⟩ := hX
  obtain ⟨F, rfl⟩ := hΦ
  obtain ⟨N, hN⟩ := exists_iterPreimage_stabilize K F I
  rw [← iterPreimage_eq_invariantSet_of_stabilize hN, ← zeroLocus_pullbackIdealSeq]
  exact isAlgebraicVariety_zeroLocus (pullbackIdealSeq F I N)

end VarietyStabilization

/-! ### Iterative radical-membership algorithm for invariant sets -/

section InvariantSetAlgorithm

/-- Symbolic composition `Compose(g, F)` mapping a list of multivariate polynomials
`g = [g₁, ..., gₘ]` to `[g₁(F(x)), ..., gₘ(F(x))]`. -/
def composeSeq {k σ : Type*} [CommSemiring k] (g : List (MvPolynomial σ k))
    (F : σ → MvPolynomial σ k) : List (MvPolynomial σ k) :=
  g.map (MvPolynomial.bind₁ F)

/-- Unfolded definition of `composeSeq`. -/
theorem composeSeq_def {k σ : Type*} [CommSemiring k] (g : List (MvPolynomial σ k))
    (F : σ → MvPolynomial σ k) :
    composeSeq g F = g.map (MvPolynomial.bind₁ F) := by
  rfl

/-- `composeSeq` on the empty list is empty. -/
@[simp]
theorem composeSeq_nil {k σ : Type*} [CommSemiring k] (F : σ → MvPolynomial σ k) :
    composeSeq ([] : List (MvPolynomial σ k)) F = [] := by
  rfl

/-- `composeSeq` on a cons cell substitutes `F` into the head and recurses on the tail. -/
@[simp]
theorem composeSeq_cons {k σ : Type*} [CommSemiring k] (p : MvPolynomial σ k)
    (g : List (MvPolynomial σ k)) (F : σ → MvPolynomial σ k) :
    composeSeq (p :: g) F = MvPolynomial.bind₁ F p :: composeSeq g F := by
  rfl

/-- Boolean radical-membership test `InRadical(gtilde, S)` returning `true` precisely when every
polynomial in `gtilde` belongs to the radical of the ideal spanned by `S`. -/
def inRadical {k σ : Type*} [CommSemiring k] (gtilde : List (MvPolynomial σ k))
    (S : Finset (MvPolynomial σ k)) : Bool :=
  @decide (∀ p ∈ gtilde, p ∈ (Ideal.span (S : Set (MvPolynomial σ k))).radical)
    (Classical.propDecidable _)

/-- `inRadical gtilde S` evaluates to `true` if and only if every polynomial in `gtilde` belongs to
`(Ideal.span (S : Set _)).radical`. -/
@[simp]
theorem inRadical_eq_true_iff {k σ : Type*} [CommSemiring k]
    {gtilde : List (MvPolynomial σ k)} {S : Finset (MvPolynomial σ k)} :
    inRadical gtilde S = true ↔
      ∀ p ∈ gtilde, p ∈ (Ideal.span (S : Set (MvPolynomial σ k))).radical := by
  unfold inRadical
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

/-- `inRadical gtilde S` evaluates to `false` if and only if some polynomial in `gtilde` fails to
belong to `(Ideal.span (S : Set _)).radical`. -/
@[simp]
theorem inRadical_eq_false_iff {k σ : Type*} [CommSemiring k]
    {gtilde : List (MvPolynomial σ k)} {S : Finset (MvPolynomial σ k)} :
    inRadical gtilde S = false ↔
      ¬ ∀ p ∈ gtilde, p ∈ (Ideal.span (S : Set (MvPolynomial σ k))).radical := by
  unfold inRadical
  exact @decide_eq_false_iff_not _ (Classical.propDecidable _)

/-- State `(Sₘ, g̃ₘ)` after `m` iterations of the `InvariantSet` while-loop body on input `(g, F)`.
At `m = 0`, `S₀` is the finite set of generators in `g` and `g̃₀ = composeSeq g F`; each step
adjoins `g̃ₘ` to `Sₘ` and updates `g̃ₘ` to `composeSeq g̃ₘ F`. -/
def invariantSetState {k σ : Type*} [CommSemiring k] (g : List (MvPolynomial σ k))
    (F : σ → MvPolynomial σ k) : ℕ → Finset (MvPolynomial σ k) × List (MvPolynomial σ k)
  | 0 => (by classical exact g.toFinset, composeSeq g F)
  | m + 1 =>
    let st := invariantSetState g F m
    (by classical exact st.1 ∪ st.2.toFinset, composeSeq st.2 F)

/-- Initial state of `invariantSetState` when `DecidableEq` is available on `MvPolynomial σ k`. -/
theorem invariantSetState_zero {k σ : Type*} [CommSemiring k] [DecidableEq (MvPolynomial σ k)]
    (g : List (MvPolynomial σ k)) (F : σ → MvPolynomial σ k) :
    invariantSetState g F 0 = (g.toFinset, composeSeq g F) := by
  apply Prod.ext
  · ext p
    simp [invariantSetState]
  · rfl

/-- Step recurrence of `invariantSetState` when `DecidableEq` is available on `MvPolynomial σ k`.
-/
theorem invariantSetState_succ {k σ : Type*} [CommSemiring k] [DecidableEq (MvPolynomial σ k)]
    (g : List (MvPolynomial σ k)) (F : σ → MvPolynomial σ k) (m : ℕ) :
    invariantSetState g F (m + 1) =
      ((invariantSetState g F m).1 ∪ (invariantSetState g F m).2.toFinset,
        composeSeq (invariantSetState g F m).2 F) := by
  apply Prod.ext
  · ext p
    simp [invariantSetState]
  · rfl

/-- The candidate list `(invariantSetState g F m).2` at step `m` equals `g.map (iterBind₁ F (m+1))`.
-/
theorem invariantSetState_snd {k σ : Type*} [CommSemiring k] (g : List (MvPolynomial σ k))
    (F : σ → MvPolynomial σ k) (m : ℕ) :
    (invariantSetState g F m).2 = g.map (iterBind₁ F (m + 1)) := by
  induction m with
  | zero =>
    change g.map (MvPolynomial.bind₁ F) = g.map (iterBind₁ F 1)
    rfl
  | succ m ih =>
    change composeSeq (invariantSetState g F m).2 F = g.map (iterBind₁ F (m + 2))
    rw [composeSeq_def, ih, List.map_map]
    rfl

private lemma coe_invariantSetState_zero_fst {k σ : Type*} [CommSemiring k]
    (g : List (MvPolynomial σ k)) (F : σ → MvPolynomial σ k) :
    ((invariantSetState g F 0).1 : Set (MvPolynomial σ k)) = {p | p ∈ g} := by
  ext p
  simp [invariantSetState]

private lemma coe_invariantSetState_succ_fst {k σ : Type*} [CommSemiring k]
    (g : List (MvPolynomial σ k)) (F : σ → MvPolynomial σ k) (m : ℕ) :
    ((invariantSetState g F (m + 1)).1 : Set (MvPolynomial σ k)) =
      ((invariantSetState g F m).1 : Set (MvPolynomial σ k)) ∪
        {p | p ∈ (invariantSetState g F m).2} := by
  ext p
  simp [invariantSetState]

/-- At step `m`, the ideal spanned by the accumulated generator set `(invariantSetState g F m).1`
equals `pullbackIdealSeq F (Ideal.span {p | p ∈ g}) m`. -/
theorem span_invariantSetState_fst {k σ : Type*} [CommSemiring k] (g : List (MvPolynomial σ k))
    (F : σ → MvPolynomial σ k) (m : ℕ) :
    Ideal.span ((invariantSetState g F m).1 : Set (MvPolynomial σ k)) =
      pullbackIdealSeq F (Ideal.span {p | p ∈ g}) m := by
  induction m with
  | zero =>
    rw [coe_invariantSetState_zero_fst, pullbackIdealSeq_zero]
  | succ m ih =>
    rw [coe_invariantSetState_succ_fst, Ideal.span_union, ih, pullbackIdealSeq_succ,
      invariantSetState_snd, Ideal.map_span]
    congr 2
    ext q
    simp

/-- The `K`-zero locus of the accumulated set `(invariantSetState g F m).1` at step `m` equals the
$m$-th iterated preimage intersection of the `K`-zero locus of `g`. -/
theorem zeroLocus_invariantSetState_fst (K : Type*) {k σ : Type*} [Field k] [Field K]
    [Algebra k K] (g : List (MvPolynomial σ k)) (F : σ → MvPolynomial σ k) (m : ℕ) :
    MvPolynomial.zeroLocus K (Ideal.span ((invariantSetState g F m).1 : Set (MvPolynomial σ k))) =
      iterPreimage (polyEvalMap K F) (MvPolynomial.zeroLocus K (Ideal.span {p | p ∈ g})) m := by
  rw [span_invariantSetState_fst, zeroLocus_pullbackIdealSeq]

/-- Algebraic characterization of the loop guard: `inRadical` holds at step `m` if and only if the
radical of `pullbackIdealSeq` stabilizes between steps `m` and `m + 1`. -/
theorem inRadical_invariantSetState_iff_radical_eq {k σ : Type*} [CommSemiring k]
    (g : List (MvPolynomial σ k)) (F : σ → MvPolynomial σ k) (m : ℕ) :
    inRadical (invariantSetState g F m).2 (invariantSetState g F m).1 = true ↔
      (pullbackIdealSeq F (Ideal.span {p | p ∈ g}) (m + 1)).radical =
        (pullbackIdealSeq F (Ideal.span {p | p ∈ g}) m).radical := by
  rw [inRadical_eq_true_iff, span_invariantSetState_fst]
  constructor
  · intro hmem
    apply le_antisymm
    · rw [← span_invariantSetState_fst, coe_invariantSetState_succ_fst, Ideal.span_union,
        span_invariantSetState_fst]
      have hle : pullbackIdealSeq F (Ideal.span {p | p ∈ g}) m ⊔
          Ideal.span {p | p ∈ (invariantSetState g F m).2} ≤
            (pullbackIdealSeq F (Ideal.span {p | p ∈ g}) m).radical :=
        sup_le Ideal.le_radical (Ideal.span_le.mpr hmem)
      exact (Ideal.radical_mono hle).trans (le_of_eq (Ideal.radical_idem _))
    · exact Ideal.radical_mono (pullbackIdealSeq_monotone F _ (Nat.le_succ m))
  · intro hrad p hp
    rw [← hrad, ← span_invariantSetState_fst]
    refine Ideal.le_radical (Ideal.subset_span ?_)
    rw [coe_invariantSetState_succ_fst]
    exact Or.inr hp

private lemma zeroLocus_radical_eq {k K σ : Type*} [Field k] [Field K] [Algebra k K]
    (I : Ideal (MvPolynomial σ k)) :
    MvPolynomial.zeroLocus K I.radical = MvPolynomial.zeroLocus K I := by
  apply le_antisymm
  · exact MvPolynomial.zeroLocus_anti_mono Ideal.le_radical
  · rw [MvPolynomial.le_zeroLocus_iff_le_vanishingIdeal]
    exact MvPolynomial.radical_le_vanishingIdeal_zeroLocus I

/-- Over an algebraically closed extension field `K` of `k` in finitely many variables `σ`,
`inRadical` returns `true` at step `m` if and only if the iterated preimage variety stabilizes at
step `m` (`Xₘ = Xₘ₊₁`). -/
theorem inRadical_invariantSetState_iff (K : Type*) {k σ : Type*} [Field k] [Field K]
    [Algebra k K] [IsAlgClosed K] [Finite σ]
    (g : List (MvPolynomial σ k)) (F : σ → MvPolynomial σ k) (m : ℕ) :
    inRadical (invariantSetState g F m).2 (invariantSetState g F m).1 = true ↔
      iterPreimage (polyEvalMap K F) (MvPolynomial.zeroLocus K (Ideal.span {p | p ∈ g})) m =
        iterPreimage (polyEvalMap K F)
          (MvPolynomial.zeroLocus K (Ideal.span {p | p ∈ g})) (m + 1) := by
  rw [inRadical_invariantSetState_iff_radical_eq, ← zeroLocus_pullbackIdealSeq,
    ← zeroLocus_pullbackIdealSeq]
  constructor
  · intro hrad
    rw [← zeroLocus_radical_eq (pullbackIdealSeq F _ m),
      ← zeroLocus_radical_eq (pullbackIdealSeq F _ (m + 1)), hrad]
  · intro hzl
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := K),
      ← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := K), hzl]

/-- Over any commutative Noetherian ring `k` in finitely many variables `σ`, the `InvariantSet`
while-loop terminates after finitely many iterations. -/
theorem invariantSetAlg_terminates {k σ : Type*} [CommRing k] [IsNoetherianRing k] [Finite σ]
    (g : List (MvPolynomial σ k)) (F : σ → MvPolynomial σ k) :
    ∃ N : ℕ, inRadical (invariantSetState g F N).2 (invariantSetState g F N).1 = true := by
  have hnoeth : IsNoetherian (MvPolynomial σ k) (MvPolynomial σ k) := inferInstance
  let radSeq : ℕ →o Ideal (MvPolynomial σ k) :=
    ⟨fun m ↦ (pullbackIdealSeq F (Ideal.span {p | p ∈ g}) m).radical,
      fun _ _ hle ↦ Ideal.radical_mono (pullbackIdealSeq_monotone F _ hle)⟩
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.mpr hnoeth radSeq
  exact ⟨N,
    (inRadical_invariantSetState_iff_radical_eq g F N).mpr (hN (N + 1) (Nat.le_succ N)).symm⟩

/-- Number of while-loop iterations executed by `invariantSetAlg` before `inRadical` first returns
`true`. -/
def invariantSetSteps {k σ : Type*} [CommRing k] [IsNoetherianRing k] [Finite σ]
    (g : List (MvPolynomial σ k)) (F : σ → MvPolynomial σ k) : ℕ :=
  @Nat.find (fun N ↦ inRadical (invariantSetState g F N).2 (invariantSetState g F N).1 = true)
    (Classical.decPred _) (invariantSetAlg_terminates g F)

/-- Output finite set of polynomials computed by the `InvariantSet` procedure on input `(g, F)`. -/
def invariantSetAlg {k σ : Type*} [CommRing k] [IsNoetherianRing k] [Finite σ]
    (g : List (MvPolynomial σ k)) (F : σ → MvPolynomial σ k) : Finset (MvPolynomial σ k) :=
  (invariantSetState g F (invariantSetSteps g F)).1

/-- Unfolded characterization of `invariantSetAlg` in terms of `invariantSetState` and
`invariantSetSteps`. -/
theorem invariantSetAlg_def {k σ : Type*} [CommRing k] [IsNoetherianRing k] [Finite σ]
    (g : List (MvPolynomial σ k)) (F : σ → MvPolynomial σ k) :
    invariantSetAlg g F = (invariantSetState g F (invariantSetSteps g F)).1 := by
  rfl

/-- Concrete rational specialization of `invariantSetAlg` for polynomials in `ℚ[x₁, ..., xₙ]`. -/
def invariantSetAlgQ {n : ℕ} (g : List (MvPolynomial (Fin n) ℚ))
    (F : Fin n → MvPolynomial (Fin n) ℚ) : Finset (MvPolynomial (Fin n) ℚ) :=
  invariantSetAlg g F

/-- Unfolded characterization of `invariantSetAlgQ`. -/
theorem invariantSetAlgQ_def {n : ℕ} (g : List (MvPolynomial (Fin n) ℚ))
    (F : Fin n → MvPolynomial (Fin n) ℚ) :
    invariantSetAlgQ g F = invariantSetAlg g F := by
  rfl

/-- At the halting step `invariantSetSteps g F`, the radical-membership test returns `true`. -/
theorem inRadical_invariantSetSteps {k σ : Type*} [CommRing k] [IsNoetherianRing k] [Finite σ]
    (g : List (MvPolynomial σ k)) (F : σ → MvPolynomial σ k) :
    inRadical (invariantSetState g F (invariantSetSteps g F)).2
      (invariantSetState g F (invariantSetSteps g F)).1 = true := by
  unfold invariantSetSteps
  exact @Nat.find_spec
    (fun N ↦ inRadical (invariantSetState g F N).2 (invariantSetState g F N).1 = true)
    (Classical.decPred _) (invariantSetAlg_terminates g F)

/-- At every step `m < invariantSetSteps g F`, the radical-membership test returns `false`. -/
theorem inRadical_eq_false_of_lt_invariantSetSteps {k σ : Type*} [CommRing k] [IsNoetherianRing k]
    [Finite σ] {g : List (MvPolynomial σ k)} {F : σ → MvPolynomial σ k} {m : ℕ}
    (hm : m < invariantSetSteps g F) :
    inRadical (invariantSetState g F m).2 (invariantSetState g F m).1 = false := by
  rw [Bool.eq_false_iff]
  unfold invariantSetSteps at hm
  exact @Nat.find_min
    (fun N ↦ inRadical (invariantSetState g F N).2 (invariantSetState g F N).1 = true)
    (Classical.decPred _) (invariantSetAlg_terminates g F) m hm

/-- Unique characterization of the halting step `invariantSetSteps g F = N`. -/
theorem invariantSetSteps_eq_iff {k σ : Type*} [CommRing k] [IsNoetherianRing k] [Finite σ]
    (g : List (MvPolynomial σ k)) (F : σ → MvPolynomial σ k) (N : ℕ) :
    invariantSetSteps g F = N ↔
      inRadical (invariantSetState g F N).2 (invariantSetState g F N).1 = true ∧
        ∀ m < N, inRadical (invariantSetState g F m).2 (invariantSetState g F m).1 = false := by
  constructor
  · rintro rfl
    exact ⟨inRadical_invariantSetSteps g F,
      fun _ hm ↦ inRadical_eq_false_of_lt_invariantSetSteps hm⟩
  · rintro ⟨hN, hlt⟩
    apply le_antisymm
    · unfold invariantSetSteps
      exact @Nat.find_min'
        (fun m ↦ inRadical (invariantSetState g F m).2 (invariantSetState g F m).1 = true)
        (Classical.decPred _) (invariantSetAlg_terminates g F) N hN
    · by_contra hgt
      have hfalse := hlt (invariantSetSteps g F) (Nat.lt_of_not_ge hgt)
      rw [inRadical_invariantSetSteps g F] at hfalse
      exact Bool.noConfusion hfalse

/-- `invariantSetSteps g F = 0` holds if and only if the initial composed polynomials already lie in
the radical of the input ideal. -/
theorem invariantSetSteps_eq_zero_iff {k σ : Type*} [CommRing k] [IsNoetherianRing k] [Finite σ]
    (g : List (MvPolynomial σ k)) (F : σ → MvPolynomial σ k) :
    invariantSetSteps g F = 0 ↔
      inRadical (composeSeq g F) (invariantSetState g F 0).1 = true := by
  rw [invariantSetSteps_eq_iff]
  simp only [Nat.not_lt_zero, IsEmpty.forall_iff, implies_true, and_true]
  rfl

/-- `0 < invariantSetSteps g F` holds if and only if the initial composed polynomials do not all lie
in the radical of the input ideal. -/
theorem invariantSetSteps_pos_iff {k σ : Type*} [CommRing k] [IsNoetherianRing k] [Finite σ]
    (g : List (MvPolynomial σ k)) (F : σ → MvPolynomial σ k) :
    0 < invariantSetSteps g F ↔
      inRadical (composeSeq g F) (invariantSetState g F 0).1 = false := by
  rw [Nat.pos_iff_ne_zero, ne_eq, invariantSetSteps_eq_zero_iff, Bool.not_eq_true]

/-- Over any algebraically closed extension field `K` of a field `k` in finitely many variables `σ`,
the common `K`-zero locus of `invariantSetAlg g F` equals the forward-invariant set of the `K`-zero
locus of `g` under `polyEvalMap K F`. -/
theorem zeroLocus_invariantSetAlg (K : Type*) {k σ : Type*} [Field k] [Field K] [Algebra k K]
    [IsAlgClosed K] [Finite σ] (g : List (MvPolynomial σ k)) (F : σ → MvPolynomial σ k) :
    MvPolynomial.zeroLocus K (Ideal.span (invariantSetAlg g F : Set (MvPolynomial σ k))) =
      invariantSet (polyEvalMap K F) (MvPolynomial.zeroLocus K (Ideal.span {p | p ∈ g})) := by
  rw [invariantSetAlg_def, zeroLocus_invariantSetState_fst]
  have hstab := (inRadical_invariantSetState_iff K g F (invariantSetSteps g F)).mp
    (inRadical_invariantSetSteps g F)
  exact iterPreimage_eq_invariantSet_of_stabilize hstab

/-- Specialization of `zeroLocus_invariantSetAlg` to rational input polynomials in `ℚ[x₁, ..., xₙ]`
and their complex zero loci in `ℂⁿ`. -/
theorem zeroLocus_invariantSetAlgQ {n : ℕ} (g : List (MvPolynomial (Fin n) ℚ))
    (F : Fin n → MvPolynomial (Fin n) ℚ) :
    MvPolynomial.zeroLocus ℂ (Ideal.span (invariantSetAlgQ g F : Set (MvPolynomial (Fin n) ℚ))) =
      invariantSet (polyEvalMap ℂ F) (MvPolynomial.zeroLocus ℂ (Ideal.span {p | p ∈ g})) :=
  zeroLocus_invariantSetAlg ℂ g F

end InvariantSetAlgorithm

/-! ### Worked planar quadratic example -/

section PlanarExample

/-- Planar linear polynomial map $F(x_1, x_2) = (2x_1 - 3x_2, x_1 + x_2)$ over `ℚ`. -/
def ex2F : Fin 2 → MvPolynomial (Fin 2) ℚ :=
  ![2 * MvPolynomial.X 0 - 3 * MvPolynomial.X 1, MvPolynomial.X 0 + MvPolynomial.X 1]

/-- Defining quadratic polynomial $g(x_1, x_2) = x_1^2 - x_2^2 + x_1 x_2$ over `ℚ`. -/
def ex2g : MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2 + MvPolynomial.X 0 * MvPolynomial.X 1

/-- First composed polynomial $g(F(x_1, x_2)) = 5x_1^2 - 15x_1 x_2 + 5x_2^2$ over `ℚ`. -/
def ex2g1 : MvPolynomial (Fin 2) ℚ :=
  5 * MvPolynomial.X 0 ^ 2 - 15 * MvPolynomial.X 0 * MvPolynomial.X 1 + 5 * MvPolynomial.X 1 ^ 2

/-- Second composed polynomial $g(F^{(2)}(x_1, x_2)) = -5x_1^2 - 35x_1 x_2 + 95x_2^2$ over `ℚ`. -/
def ex2g2 : MvPolynomial (Fin 2) ℚ :=
  -5 * MvPolynomial.X 0 ^ 2 - 35 * MvPolynomial.X 0 * MvPolynomial.X 1 + 95 * MvPolynomial.X 1 ^ 2

/-- Exact symbolic evaluation of `MvPolynomial.bind₁ ex2F ex2g`. -/
theorem bind₁_ex2F_ex2g : MvPolynomial.bind₁ ex2F ex2g = ex2g1 := by
  simp only [ex2g, ex2g1, ex2F, map_add, map_sub, map_mul, map_pow, MvPolynomial.bind₁_X_right,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- The initial composition `composeSeq [ex2g] ex2F` equals `[5x₁² - 15x₁x₂ + 5x₂²]`. -/
theorem ex2_compose_step1 : composeSeq [ex2g] ex2F = [ex2g1] := by
  rw [composeSeq_cons, composeSeq_nil, bind₁_ex2F_ex2g]

/-- Counterexample witnessing that the printed intermediate polynomial
`5x₁² - 15x₂x₂ + 5x₂²` differs from `MvPolynomial.bind₁ ex2F ex2g`: at `(1, -1)` the true
composition evaluates to `25`, whereas `5x₁² - 15x₂x₂ + 5x₂²` evaluates to `-5`. -/
theorem ex2_printed_compose_discrepancy :
    MvPolynomial.eval (![1, -1] : Fin 2 → ℚ) (MvPolynomial.bind₁ ex2F ex2g) = 25 ∧
      MvPolynomial.eval (![1, -1] : Fin 2 → ℚ)
        (5 * MvPolynomial.X 0 ^ 2 - 15 * MvPolynomial.X 1 * MvPolynomial.X 1 +
          5 * MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℚ) = -5 ∧
      MvPolynomial.bind₁ ex2F ex2g ≠
        (5 * MvPolynomial.X 0 ^ 2 - 15 * MvPolynomial.X 1 * MvPolynomial.X 1 +
          5 * MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℚ) := by
  have heval1 : MvPolynomial.eval (![1, -1] : Fin 2 → ℚ) (MvPolynomial.bind₁ ex2F ex2g) = 25 := by
    rw [bind₁_ex2F_ex2g]
    simp only [ex2g1, map_add, map_sub, map_mul, map_pow, map_ofNat, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have heval2 : MvPolynomial.eval (![1, -1] : Fin 2 → ℚ)
      (5 * MvPolynomial.X 0 ^ 2 - 15 * MvPolynomial.X 1 * MvPolynomial.X 1 +
        5 * MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℚ) = -5 := by
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  refine ⟨heval1, heval2, fun heq ↦ ?_⟩
  have hcongr := congrArg (MvPolynomial.eval (![1, -1] : Fin 2 → ℚ)) heq
  rw [heval1, heval2] at hcongr
  norm_num at hcongr

/-- On the initial state `(S, g̃) = ({ex2g}, [ex2g1])`, `inRadical` returns `false`, witnessed by
the golden-ratio root `((√5 - 1)/2, 1) ∈ ℂ²` of `ex2g` at which `ex2g1` is nonzero. -/
theorem ex2_inRadical_step1_false : inRadical (composeSeq [ex2g] ex2F) {ex2g} = false := by
  rw [ex2_compose_step1, inRadical_eq_false_iff]
  intro hmem
  obtain ⟨k, hk⟩ := hmem ex2g1 (List.mem_singleton.mpr rfl)
  rw [Finset.coe_singleton, Ideal.mem_span_singleton] at hk
  obtain ⟨q, hq⟩ := hk
  let pt : Fin 2 → ℂ := ![((-1 + Real.sqrt 5 : ℝ) : ℂ) / 2, 1]
  have hsqR : (Real.sqrt 5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsqC : ((Real.sqrt 5 : ℝ) : ℂ) ^ 2 = 5 := by exact_mod_cast hsqR
  have hpt_g : MvPolynomial.aeval pt ex2g = 0 := by
    simp only [ex2g, pt, map_add, map_sub, map_mul, map_pow, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.ofReal_add,
      Complex.ofReal_neg, Complex.ofReal_one]
    linear_combination (1 / 4 : ℂ) * hsqC
  have hpt_g1 : MvPolynomial.aeval pt ex2g1 ≠ 0 := by
    simp only [ex2g1, pt, map_add, map_sub, map_mul, map_pow, map_ofNat, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.ofReal_add,
      Complex.ofReal_neg, Complex.ofReal_one]
    intro hzero
    have hsqrt2 : ((Real.sqrt 5 : ℝ) : ℂ) = 2 := by
      linear_combination (-1 / 10 : ℂ) * hzero + (1 / 8 : ℂ) * hsqC
    have hbad : (5 : ℂ) = 4 := by
      calc (5 : ℂ) = ((Real.sqrt 5 : ℝ) : ℂ) ^ 2 := hsqC.symm
        _ = 2 ^ 2 := by rw [hsqrt2]
        _ = 4 := by norm_num
    norm_num at hbad
  have hpow : (MvPolynomial.aeval pt ex2g1) ^ k = 0 := by
    rw [← map_pow, hq, map_mul, hpt_g, zero_mul]
  exact hpt_g1 (eq_zero_of_pow_eq_zero hpow)

/-- Exact symbolic evaluation of the second composition `composeSeq [ex2g1] ex2F = [ex2g2]`. -/
theorem ex2_compose_step2 : composeSeq [ex2g1] ex2F = [ex2g2] := by
  rw [composeSeq_cons, composeSeq_nil]
  congr 1
  simp only [ex2g1, ex2g2, ex2F, map_add, map_sub, map_mul, map_pow, map_ofNat,
    MvPolynomial.bind₁_X_right, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private lemma ex2_X0_pow_three_mem_span :
    (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ 3 ∈
      Ideal.span ({ex2g, ex2g1} : Set (MvPolynomial (Fin 2) ℚ)) := by
  have h10 : 10 * (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ 3 =
      (10 * MvPolynomial.X 0 - 5 * MvPolynomial.X 1) * ex2g - MvPolynomial.X 1 * ex2g1 := by
    simp only [ex2g, ex2g1]
    ring
  have hmem10 : 10 * (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ 3 ∈
      Ideal.span ({ex2g, ex2g1} : Set (MvPolynomial (Fin 2) ℚ)) := by
    rw [h10]
    exact Ideal.sub_mem _
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  have hscale : MvPolynomial.C (1 / 10 : ℚ) *
      (10 * (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ 3) = MvPolynomial.X 0 ^ 3 := by
    have hc : (MvPolynomial.C (1 / 10 : ℚ) : MvPolynomial (Fin 2) ℚ) * 10 = 1 := by
      rw [← map_ofNat MvPolynomial.C 10, ← map_mul, show (1 / 10 : ℚ) * 10 = 1 by norm_num,
        map_one]
    rw [← mul_assoc, hc, one_mul]
  rw [← hscale]
  exact Ideal.mul_mem_left _ _ hmem10

private lemma ex2_X1_pow_three_mem_span :
    (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ^ 3 ∈
      Ideal.span ({ex2g, ex2g1} : Set (MvPolynomial (Fin 2) ℚ)) := by
  have h10 : 10 * (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ^ 3 =
      (10 * MvPolynomial.X 0 - 25 * MvPolynomial.X 1) * ex2g -
        (2 * MvPolynomial.X 0 + 3 * MvPolynomial.X 1) * ex2g1 := by
    simp only [ex2g, ex2g1]
    ring
  have hmem10 : 10 * (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ^ 3 ∈
      Ideal.span ({ex2g, ex2g1} : Set (MvPolynomial (Fin 2) ℚ)) := by
    rw [h10]
    exact Ideal.sub_mem _
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  have hscale : MvPolynomial.C (1 / 10 : ℚ) *
      (10 * (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ^ 3) = MvPolynomial.X 1 ^ 3 := by
    have hc : (MvPolynomial.C (1 / 10 : ℚ) : MvPolynomial (Fin 2) ℚ) * 10 = 1 := by
      rw [← map_ofNat MvPolynomial.C 10, ← map_mul, show (1 / 10 : ℚ) * 10 = 1 by norm_num,
        map_one]
    rw [← mul_assoc, hc, one_mul]
  rw [← hscale]
  exact Ideal.mul_mem_left _ _ hmem10

/-- The complex zero locus of `{ex2g, ex2g1}` in `ℂ²` consists solely of the origin `{0}`. -/
theorem ex2_zeroLocus_step1_eq_singleton_zero :
    MvPolynomial.zeroLocus ℂ (Ideal.span ({ex2g, ex2g1} : Set (MvPolynomial (Fin 2) ℚ))) =
      {0} := by
  ext x
  rw [Set.mem_singleton_iff]
  constructor
  · intro hx
    rw [MvPolynomial.mem_zeroLocus_iff] at hx
    have hx0 : x 0 = 0 := by
      have h0 := hx _ ex2_X0_pow_three_mem_span
      simp only [map_pow, MvPolynomial.aeval_X] at h0
      exact eq_zero_of_pow_eq_zero h0
    have hx1 : x 1 = 0 := by
      have h1 := hx _ ex2_X1_pow_three_mem_span
      simp only [map_pow, MvPolynomial.aeval_X] at h1
      exact eq_zero_of_pow_eq_zero h1
    ext i
    fin_cases i
    · exact hx0
    · exact hx1
  · rintro rfl
    rw [MvPolynomial.zeroLocus_span]
    rintro p (rfl | rfl) <;> simp [ex2g, ex2g1]

/-- After one loop iteration (`S = {ex2g, ex2g1}` and `g̃ = [ex2g2]`), `inRadical` returns `true`.
-/
theorem ex2_inRadical_step2_true :
    inRadical [ex2g2] ({ex2g, ex2g1} : Finset (MvPolynomial (Fin 2) ℚ)) = true := by
  rw [inRadical_eq_true_iff]
  rintro p hp
  rw [List.mem_singleton] at hp
  subst hp
  rw [Finset.coe_insert, Finset.coe_singleton]
  set J := (Ideal.span ({ex2g, ex2g1} : Set (MvPolynomial (Fin 2) ℚ))).radical
  have hX0 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ∈ J := ⟨3, ex2_X0_pow_three_mem_span⟩
  have hX1 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ∈ J := ⟨3, ex2_X1_pow_three_mem_span⟩
  change ex2g2 ∈ J
  rw [show ex2g2 = (-5 * MvPolynomial.X 0) * MvPolynomial.X 0 -
      (35 * MvPolynomial.X 0) * MvPolynomial.X 1 +
      (95 * MvPolynomial.X 1) * MvPolynomial.X 1 by simp only [ex2g2]; ring]
  exact J.add_mem (J.sub_mem (J.mul_mem_left _ hX0) (J.mul_mem_left _ hX1)) (J.mul_mem_left _ hX1)

/-- The `InvariantSet` algorithm halts after exactly `1` iteration on `([ex2g], ex2F)` and returns
the generator set `{ex2g, ex2g1}`. -/
theorem ex2_invariantSetAlg_eq :
    invariantSetSteps [ex2g] ex2F = 1 ∧
      invariantSetAlg [ex2g] ex2F = ({ex2g, ex2g1} : Finset (MvPolynomial (Fin 2) ℚ)) := by
  have hst0 : invariantSetState [ex2g] ex2F 0 = ({ex2g}, [ex2g1]) := by
    rw [invariantSetState_zero, ex2_compose_step1, List.toFinset_cons, List.toFinset_nil,
      Finset.insert_empty]
  have hst1 : invariantSetState [ex2g] ex2F 1 = ({ex2g, ex2g1}, [ex2g2]) := by
    rw [invariantSetState_succ, hst0, ex2_compose_step2, List.toFinset_cons, List.toFinset_nil,
      Finset.insert_empty]
    apply Prod.ext
    · ext p
      simp
    · rfl
  have hsteps : invariantSetSteps [ex2g] ex2F = 1 := by
    rw [invariantSetSteps_eq_iff]
    refine ⟨?_, fun m hm ↦ ?_⟩
    · rw [hst1]
      exact ex2_inRadical_step2_true
    · obtain rfl : m = 0 := Nat.lt_one_iff.mp hm
      rw [hst0, ← ex2_compose_step1]
      exact ex2_inRadical_step1_false
  refine ⟨hsteps, ?_⟩
  rw [invariantSetAlg_def, hsteps, hst1]

/-- The forward-invariant set $S_{(F, \mathbf{V}(g))} \subseteq \mathbb{C}^2$ equals the common
complex zero locus of `{ex2g, ex2g1}`, which is `{0}`. -/
theorem ex2_invariantSet_eq :
    invariantSet (polyEvalMap ℂ ex2F) (MvPolynomial.zeroLocus ℂ (Ideal.span {ex2g})) =
      MvPolynomial.zeroLocus ℂ (Ideal.span ({ex2g, ex2g1} : Set (MvPolynomial (Fin 2) ℚ))) ∧
    invariantSet (polyEvalMap ℂ ex2F) (MvPolynomial.zeroLocus ℂ (Ideal.span {ex2g})) = {0} := by
  have hset : ({p : MvPolynomial (Fin 2) ℚ | p ∈ [ex2g]} : Set _) = {ex2g} := by
    ext p
    simp
  have hinv : invariantSet (polyEvalMap ℂ ex2F) (MvPolynomial.zeroLocus ℂ (Ideal.span {ex2g})) =
      MvPolynomial.zeroLocus ℂ (Ideal.span ({ex2g, ex2g1} : Set (MvPolynomial (Fin 2) ℚ))) := by
    rw [← hset, ← zeroLocus_invariantSetAlg ℂ [ex2g] ex2F, ex2_invariantSetAlg_eq.2,
      Finset.coe_insert, Finset.coe_singleton]
  exact ⟨hinv, hinv.trans ex2_zeroLocus_step1_eq_singleton_zero⟩

end PlanarExample

end

end Papers.arxiv_2505_00620
