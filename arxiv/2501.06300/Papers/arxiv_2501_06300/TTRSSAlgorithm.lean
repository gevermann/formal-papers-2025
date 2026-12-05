module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
José Ramón Pareja Monturiol, Alejandro Pozas-Kerstjens, and David Pérez-García,
"Tensorization of neural networks for improved privacy and interpretability",
arXiv:2501.06300 (v3; SciPost Phys. Core 8, 095 (2025), DOI: 10.21468/SciPostPhysCore.8.4.095),
https://arxiv.org/abs/2501.06300. Original paper copyright (c) 2025-2026 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain.Functional
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Papers.arxiv_2501_06300.CoreEquations
public import TauCeti.Analysis.Matrix.Frobenius

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# TT-RSS Algorithm: Pivot Sketching, Recursive Left Sketches, and Continuous Fitting

Formalization of the Tensor Train via Recursive Sketching from Samples (TT-RSS) algorithm in
`arXiv:2501.06300v3`, proved under standard Lean axioms: pivot projection bounds, nested pivot
interpolation sets, preliminary left/right sketch matrices, recursive left-sketch composition
(with counterexample for deduplicated index-equality), low-rank trimming, exact recovery for
sketched Core Determining Equations and Frobenius least-squares solving, and continuous embedding
fitting (including orthonormal projection and trivial-embedding reduction). Nested TT-CI and the
joint witness live in `Papers.«arxiv-2501.06300».CrossInterpolation`.

## Main declarations

* Pivot projections and counts (`Papers.«arxiv-2501.06300».pivotPrefix`,
  `Papers.«arxiv-2501.06300».pivotSuffix`, `Papers.«arxiv-2501.06300».pivotInterval`,
  `Papers.«arxiv-2501.06300».uniquePrefixCount`, `Papers.«arxiv-2501.06300».uniqueSuffixCount`,
  `Papers.«arxiv-2501.06300».uniqueIntervalCount`,
  `Papers.«arxiv-2501.06300».uniquePrefixCount_le_prod`,
  `Papers.«arxiv-2501.06300».uniqueSuffixCount_le_prod`,
  `Papers.«arxiv-2501.06300».uniqueIntervalCount_le_prod`,
  `Papers.«arxiv-2501.06300».uniqueIntervalCount_le_mode_prod`,
  `Papers.«arxiv-2501.06300».pivotPrefix_nested`,
  `Papers.«arxiv-2501.06300».pivotSuffix_nested`).
* Preliminary and recursive sketches (`Papers.«arxiv-2501.06300».leftSketchMat`,
  `Papers.«arxiv-2501.06300».rightProjMat`, `Papers.«arxiv-2501.06300».rightSketchMat`,
  `Papers.«arxiv-2501.06300».stepSketch`, `Papers.«arxiv-2501.06300».stepSketchPaper`,
  `Papers.«arxiv-2501.06300».leftSketchMat_mul_transpose_eq_one`,
  `Papers.«arxiv-2501.06300».leftSketchMat_recurrence`,
  `Papers.«arxiv-2501.06300».leftSketchMat_recurrence_raw`,
  `Papers.«arxiv-2501.06300».erratum2_recursive_step_dedup_counterexample`).
* Sketched CDEs, trimming, and exact recovery (`Papers.«arxiv-2501.06300».barPhi`,
  `Papers.«arxiv-2501.06300».tildePhi`,
  `Papers.«arxiv-2501.06300».exists_trimming_factorization_of_rank_le`,
  `Papers.«arxiv-2501.06300».exists_trimming_factorization_of_rank_eq`,
  `Papers.«arxiv-2501.06300».systemMat`, `Papers.«arxiv-2501.06300».SatisfiesSketchedCDE`,
  `Papers.«arxiv-2501.06300».IsLeastSquaresMatSol`,
  `Papers.«arxiv-2501.06300».barPhi_eq_sketch_contraction`,
  `Papers.«arxiv-2501.06300».tildePhi_eq_sketch_contraction`,
  `Papers.«arxiv-2501.06300».systemMat_eq_leftSketchMat_mul`,
  `Papers.«arxiv-2501.06300».sketchedCDE_exact_recovery_of_full_rank`).
* Continuous TT-RSS, orthonormal fitting, and trivial embedding
  (`Papers.«arxiv-2501.06300».embeddingMat`, `Papers.«arxiv-2501.06300».trivialEmbedding`,
  `Papers.«arxiv-2501.06300».contStepSketch`, `Papers.«arxiv-2501.06300».contSystemMat`,
  `Papers.«arxiv-2501.06300».trivialEmbedding_eq_discrete`,
  `Papers.«arxiv-2501.06300».fitting_exact_of_full_row_rank`,
  `Papers.«arxiv-2501.06300».orthonormal_fitting_exact`,
  `Papers.«arxiv-2501.06300».contSystemMat_eq_eval_at_pivots`).

## Source correspondence

Corresponds to `tensorization.tex` (`arXiv:2501.06300v3`, SciPost
Phys. Core 8, 095 (2025)), Sections 1.3, 2.1–2.3, and 3.1 (with Section 2.5 TT-CI formalized in
`Papers.«arxiv-2501.06300».CrossInterpolation`):
* Pivot subsets, Remark 2.2, and nestedness: `pivotPrefix`, `pivotSuffix`, `pivotInterval`,
  `uniquePrefixCount`, `uniqueSuffixCount`, `uniqueIntervalCount`, `uniquePrefixCount_le_prod`,
  `uniqueSuffixCount_le_prod`, `uniqueIntervalCount_le_prod`, `uniqueIntervalCount_le_mode_prod`,
  `pivotPrefix_nested`, `pivotSuffix_nested`.
* Left/right sketches and recursive formulation (eqs. (2.7)–(2.11)):
  `leftSketchMat`, `rightProjMat`, `rightSketchMat`, `stepSketch`,
  `stepSketchPaper`, `leftSketchMat_mul_transpose_eq_one`, `leftSketchMat_recurrence`,
  `leftSketchMat_recurrence_raw`, and `erratum2_recursive_step_dedup_counterexample`.
* Sketching, Trimming, SystemForming, and Solving (eqs. (2.12)–(2.16)): `barPhi`,
  `tildePhi`, `exists_trimming_factorization_of_rank_le`,
  `exists_trimming_factorization_of_rank_eq`, `systemMat`, `SatisfiesSketchedCDE`,
  `IsLeastSquaresMatSol`, `barPhi_eq_sketch_contraction`, `tildePhi_eq_sketch_contraction`,
  `systemMat_eq_leftSketchMat_mul`, `sketchedCDE_exact_recovery_of_full_rank`.
* Continuous TT-RSS, orthonormal fitting, and trivial-embedding reduction
  (eqs. (2.17)–(2.26)): `embeddingMat`, `trivialEmbedding`, `trivialEmbedding_eq_discrete`,
  `fitting_exact_of_full_row_rank`, `orthonormal_fitting_exact`, `contStepSketch`, `contSystemMat`,
  `contSystemMat_eq_eval_at_pivots`.
-/

@[expose] public section

namespace Papers.arxiv_2501_06300

open TensorTrain
open scoped Matrix Matrix.Norms.Frobenius

/-! ### 1. Pivot projections, cardinality bounds, and nested interpolation sets -/

section PivotSubsets

variable {d N : ℕ} {X : Fin d → Type*}

/-- The `k`-prefix projection of a pivot table `pivots : Fin N → (q : Fin d) → X q`. -/
def pivotPrefix (pivots : Fin N → (q : Fin d) → X q) (k : ℕ) :
    Fin N → (q : {q : Fin d // q.1 < k}) → X q.1 :=
  fun i q ↦ pivots i q.1

/-- Definitional expansion of `pivotPrefix`. -/
theorem pivotPrefix_def (pivots : Fin N → (q : Fin d) → X q) (k : ℕ) :
    pivotPrefix pivots k = fun i (q : {q : Fin d // q.1 < k}) ↦ pivots i q.1 := by rfl

/-- Entrywise evaluation of `pivotPrefix`. -/
@[simp, grind =] theorem pivotPrefix_apply (pivots : Fin N → (q : Fin d) → X q) (k : ℕ)
    (i : Fin N) (q : {q : Fin d // q.1 < k}) :
    pivotPrefix pivots k i q = pivots i q.1 := by rfl

/-- The `k`-suffix projection of a pivot table `pivots : Fin N → (q : Fin d) → X q`. -/
def pivotSuffix (pivots : Fin N → (q : Fin d) → X q) (k : ℕ) :
    Fin N → (q : {q : Fin d // k ≤ q.1}) → X q.1 :=
  fun i q ↦ pivots i q.1

/-- Definitional expansion of `pivotSuffix`. -/
theorem pivotSuffix_def (pivots : Fin N → (q : Fin d) → X q) (k : ℕ) :
    pivotSuffix pivots k = fun i (q : {q : Fin d // k ≤ q.1}) ↦ pivots i q.1 := by rfl

/-- Entrywise evaluation of `pivotSuffix`. -/
@[simp, grind =] theorem pivotSuffix_apply (pivots : Fin N → (q : Fin d) → X q) (k : ℕ)
    (i : Fin N) (q : {q : Fin d // k ≤ q.1}) :
    pivotSuffix pivots k i q = pivots i q.1 := by rfl

/-- The `[a, b]`-interval projection of a pivot table `pivots : Fin N → (q : Fin d) → X q`. -/
def pivotInterval (pivots : Fin N → (q : Fin d) → X q) (a b : ℕ) :
    Fin N → (q : {q : Fin d // a ≤ q.1 ∧ q.1 ≤ b}) → X q.1 :=
  fun i q ↦ pivots i q.1

/-- Definitional expansion of `pivotInterval`. -/
theorem pivotInterval_def (pivots : Fin N → (q : Fin d) → X q) (a b : ℕ) :
    pivotInterval pivots a b =
      fun i (q : {q : Fin d // a ≤ q.1 ∧ q.1 ≤ b}) ↦ pivots i q.1 := by rfl

/-- Entrywise evaluation of `pivotInterval`. -/
@[simp, grind =] theorem pivotInterval_apply (pivots : Fin N → (q : Fin d) → X q) (a b : ℕ)
    (i : Fin N) (q : {q : Fin d // a ≤ q.1 ∧ q.1 ≤ b}) :
    pivotInterval pivots a b i q = pivots i q.1 := by rfl

/-- Number `N_{1:k}` of unique `k`-prefix tuples among `pivots`. -/
noncomputable def uniquePrefixCount (pivots : Fin N → (q : Fin d) → X q) (k : ℕ) : ℕ :=
  (@Finset.image _ _ (Classical.decEq _) (pivotPrefix pivots k) Finset.univ).card

/-- Definitional expansion of `uniquePrefixCount`. -/
theorem uniquePrefixCount_def (pivots : Fin N → (q : Fin d) → X q) (k : ℕ) :
    uniquePrefixCount pivots k =
      (@Finset.image _ _ (Classical.decEq _) (pivotPrefix pivots k) Finset.univ).card := by rfl

/-- Number `N_{k:d}` of unique `k`-suffix tuples among `pivots`. -/
noncomputable def uniqueSuffixCount (pivots : Fin N → (q : Fin d) → X q) (k : ℕ) : ℕ :=
  (@Finset.image _ _ (Classical.decEq _) (pivotSuffix pivots k) Finset.univ).card

/-- Definitional expansion of `uniqueSuffixCount`. -/
theorem uniqueSuffixCount_def (pivots : Fin N → (q : Fin d) → X q) (k : ℕ) :
    uniqueSuffixCount pivots k =
      (@Finset.image _ _ (Classical.decEq _) (pivotSuffix pivots k) Finset.univ).card := by rfl

/-- Number `N_{a:b}` of unique `[a, b]`-interval tuples among `pivots`. -/
noncomputable def uniqueIntervalCount (pivots : Fin N → (q : Fin d) → X q) (a b : ℕ) : ℕ :=
  (@Finset.image _ _ (Classical.decEq _) (pivotInterval pivots a b) Finset.univ).card

/-- Definitional expansion of `uniqueIntervalCount`. -/
theorem uniqueIntervalCount_def (pivots : Fin N → (q : Fin d) → X q) (a b : ℕ) :
    uniqueIntervalCount pivots a b =
      (@Finset.image _ _ (Classical.decEq _) (pivotInterval pivots a b) Finset.univ).card := by
  rfl

/-- Upper bound `N_{1:k} ≤ min N (∏_{q < k} d_q)` on unique discrete prefix tuples. -/
theorem uniquePrefixCount_le_prod {n : Fin d → ℕ}
    (pivots : Fin N → (q : Fin d) → Fin (n q)) (k : ℕ) :
    uniquePrefixCount pivots k ≤ min N (∏ q : {q : Fin d // q.1 < k}, n q.1) := by
  refine le_min ?_ ?_
  · calc uniquePrefixCount pivots k
        = (@Finset.image _ _ (Classical.decEq _)
            (pivotPrefix pivots k) Finset.univ).card := rfl
      _ ≤ (Finset.univ : Finset (Fin N)).card :=
          @Finset.card_image_le _ _ _ _ (Classical.decEq _)
      _ = N := Fintype.card_fin N
  · calc uniquePrefixCount pivots k
        = (@Finset.image _ _ (Classical.decEq _)
            (pivotPrefix pivots k) Finset.univ).card := rfl
      _ ≤ Fintype.card (PrefixIdx d n k) := Finset.card_le_univ _
      _ = ∏ q : {q : Fin d // q.1 < k}, n q.1 := by
          simp only [Fintype.card_pi, Fintype.card_fin]

/-- Upper bound `N_{k:d} ≤ min N (∏_{q ≥ k} d_q)` on unique discrete suffix tuples. -/
theorem uniqueSuffixCount_le_prod {n : Fin d → ℕ}
    (pivots : Fin N → (q : Fin d) → Fin (n q)) (k : ℕ) :
    uniqueSuffixCount pivots k ≤ min N (∏ q : {q : Fin d // k ≤ q.1}, n q.1) := by
  refine le_min ?_ ?_
  · calc uniqueSuffixCount pivots k
        = (@Finset.image _ _ (Classical.decEq _)
            (pivotSuffix pivots k) Finset.univ).card := rfl
      _ ≤ (Finset.univ : Finset (Fin N)).card :=
          @Finset.card_image_le _ _ _ _ (Classical.decEq _)
      _ = N := Fintype.card_fin N
  · calc uniqueSuffixCount pivots k
        = (@Finset.image _ _ (Classical.decEq _)
            (pivotSuffix pivots k) Finset.univ).card := rfl
      _ ≤ Fintype.card (SuffixIdx d n k) := Finset.card_le_univ _
      _ = ∏ q : {q : Fin d // k ≤ q.1}, n q.1 := by
          simp only [Fintype.card_pi, Fintype.card_fin]

/-- Upper bound `N_{a:b} ≤ min N (∏_{a ≤ q ≤ b} d_q)` on unique discrete `[a, b]`-interval
tuples. -/
theorem uniqueIntervalCount_le_prod {n : Fin d → ℕ}
    (pivots : Fin N → (q : Fin d) → Fin (n q)) (a b : ℕ) :
    uniqueIntervalCount pivots a b ≤
      min N (∏ q : {q : Fin d // a ≤ q.1 ∧ q.1 ≤ b}, n q.1) := by
  refine le_min ?_ ?_
  · calc uniqueIntervalCount pivots a b
        = (@Finset.image _ _ (Classical.decEq _)
            (pivotInterval pivots a b) Finset.univ).card := rfl
      _ ≤ (Finset.univ : Finset (Fin N)).card :=
          @Finset.card_image_le _ _ _ _ (Classical.decEq _)
      _ = N := Fintype.card_fin N
  · calc uniqueIntervalCount pivots a b
        = (@Finset.image _ _ (Classical.decEq _)
            (pivotInterval pivots a b) Finset.univ).card := rfl
      _ ≤ Fintype.card ((q : {q : Fin d // a ≤ q.1 ∧ q.1 ≤ b}) → Fin (n q.1)) :=
          Finset.card_le_univ _
      _ = ∏ q : {q : Fin d // a ≤ q.1 ∧ q.1 ≤ b}, n q.1 := by
          simp only [Fintype.card_pi, Fintype.card_fin]

/-- Mode-dimension product bound `N_{a:b} ≤ ∏_{a ≤ q ≤ b} d_q` on unique discrete
`[a, b]`-interval tuples. -/
theorem uniqueIntervalCount_le_mode_prod {n : Fin d → ℕ}
    (pivots : Fin N → (q : Fin d) → Fin (n q)) (a b : ℕ) :
    uniqueIntervalCount pivots a b ≤ ∏ q : {q : Fin d // a ≤ q.1 ∧ q.1 ≤ b}, n q.1 :=
  (uniqueIntervalCount_le_prod pivots a b).trans (min_le_right _ _)

/-- Nestedness of prefix interpolation sets extracted from pivots: every `(k + 1)`-prefix tuple
in the pivot image splits via `prefixStepEquiv` into a `k`-prefix tuple in the pivot image and a
mode-`k` coordinate. -/
theorem pivotPrefix_nested {n : Fin d → ℕ} (pivots : Fin N → (q : Fin d) → Fin (n q))
    (k : ℕ) (hk : k < d) (u : PrefixIdx d n (k + 1))
    (hu : u ∈ Set.range (pivotPrefix pivots (k + 1))) :
    (prefixStepEquiv (n := n) k hk u).1 ∈ Set.range (pivotPrefix pivots k) := by
  obtain ⟨i, rfl⟩ := hu
  exact ⟨i, funext fun _ ↦ rfl⟩

/-- Nestedness of suffix interpolation sets extracted from pivots: every `k`-suffix tuple in the
pivot image splits via `suffixStepEquiv` into a mode-`k` coordinate and a `(k + 1)`-suffix tuple in
the pivot image. -/
theorem pivotSuffix_nested {n : Fin d → ℕ} (pivots : Fin N → (q : Fin d) → Fin (n q))
    (k : ℕ) (hk : k < d) (v : SuffixIdx d n k)
    (hv : v ∈ Set.range (pivotSuffix pivots k)) :
    (suffixStepEquiv (n := n) k hk v).2 ∈ Set.range (pivotSuffix pivots (k + 1)) := by
  obtain ⟨i, rfl⟩ := hv
  exact ⟨i, funext fun _ ↦ rfl⟩

end PivotSubsets

/-! ### 2. Preliminary projections and recursive left sketches -/

section Sketches

variable {d : ℕ} {n : Fin d → ℕ} {R : Type*}

/-- Preliminary left sketch projection matrix `P_{1:k}(i, u) = δ_{I i, u}` restricting rows to the
selected prefix multi-indices `I : Fin m → PrefixIdx d n k`. -/
noncomputable def leftSketchMat [Zero R] [One R] {k m : ℕ} (I : Fin m → PrefixIdx d n k) :
    Matrix (Fin m) (PrefixIdx d n k) R :=
  have := Classical.decEq (PrefixIdx d n k)
  Matrix.of fun i u ↦ if I i = u then 1 else 0

/-- Definitional expansion of `leftSketchMat`. -/
theorem leftSketchMat_def [Zero R] [One R] {k m : ℕ} (I : Fin m → PrefixIdx d n k) :
    leftSketchMat (R := R) I =
      have := Classical.decEq (PrefixIdx d n k)
      Matrix.of fun i u ↦ if I i = u then 1 else 0 := by rfl

/-- Entrywise evaluation of `leftSketchMat`. -/
@[simp, grind =] theorem leftSketchMat_apply [Zero R] [One R] {k m : ℕ}
    (I : Fin m → PrefixIdx d n k) (i : Fin m) (u : PrefixIdx d n k) :
    leftSketchMat (R := R) I i u =
      have := Classical.decEq (PrefixIdx d n k)
      if I i = u then 1 else 0 := by rfl

/-- Preliminary right projection matrix `P_{k:d}ᵀ(v, j) = δ_{v, J j}` restricting columns to the
selected suffix multi-indices `J : Fin m → SuffixIdx d n k`. -/
noncomputable def rightProjMat [Zero R] [One R] {k m : ℕ} (J : Fin m → SuffixIdx d n k) :
    Matrix (SuffixIdx d n k) (Fin m) R :=
  have := Classical.decEq (SuffixIdx d n k)
  Matrix.of fun v j ↦ if v = J j then 1 else 0

/-- Definitional expansion of `rightProjMat`. -/
theorem rightProjMat_def [Zero R] [One R] {k m : ℕ} (J : Fin m → SuffixIdx d n k) :
    rightProjMat (R := R) J =
      have := Classical.decEq (SuffixIdx d n k)
      Matrix.of fun v j ↦ if v = J j then 1 else 0 := by rfl

/-- Entrywise evaluation of `rightProjMat`. -/
@[simp, grind =] theorem rightProjMat_apply [Zero R] [One R] {k m : ℕ}
    (J : Fin m → SuffixIdx d n k) (v : SuffixIdx d n k) (j : Fin m) :
    rightProjMat (R := R) J v j =
      have := Classical.decEq (SuffixIdx d n k)
      if v = J j then 1 else 0 := by rfl

/-- Right sketch matrix `T_k = P_{k:d}ᵀ * U_k` combining suffix restriction with a sketching matrix
`U : Matrix (Fin m) (Fin p) R`. -/
noncomputable def rightSketchMat [Semiring R] {k m p : ℕ} (J : Fin m → SuffixIdx d n k)
    (U : Matrix (Fin m) (Fin p) R) : Matrix (SuffixIdx d n k) (Fin p) R :=
  rightProjMat J * U

/-- Definitional expansion of `rightSketchMat`. -/
theorem rightSketchMat_def [Semiring R] {k m p : ℕ} (J : Fin m → SuffixIdx d n k)
    (U : Matrix (Fin m) (Fin p) R) :
    rightSketchMat J U = rightProjMat J * U := by rfl

/-- Entrywise evaluation of `rightSketchMat`. -/
@[simp, grind =] theorem rightSketchMat_apply [Semiring R] {k m p : ℕ}
    (J : Fin m → SuffixIdx d n k) (U : Matrix (Fin m) (Fin p) R)
    (v : SuffixIdx d n k) (γ : Fin p) :
    rightSketchMat J U v γ =
      ∑ η : Fin m, rightProjMat (R := R) J v η * U η γ := by rfl

/-- Orthogonality of `leftSketchMat I` when `I` is injective (`P * Pᵀ = 1`). -/
theorem leftSketchMat_mul_transpose_eq_one [Semiring R] {k m : ℕ}
    {I : Fin m → PrefixIdx d n k} (hI : Function.Injective I) :
    leftSketchMat (R := R) I * (leftSketchMat (R := R) I)ᵀ = 1 := by
  classical
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, leftSketchMat_apply, Matrix.one_apply]
  have hterm : ∀ u : PrefixIdx d n k,
      ((have := Classical.decEq (PrefixIdx d n k)
        if I i = u then (1 : R) else 0) *
        (have := Classical.decEq (PrefixIdx d n k)
        if I j = u then 1 else 0)) =
        if u = I i then (if i = j then 1 else 0) else 0 := by
    intro u
    by_cases hui : u = I i
    · subst hui
      by_cases hij : i = j
      · subst hij; simp
      · have hne : I j ≠ I i := fun h ↦ hij (hI h).symm
        simp [hij, hne]
    · have hne : I i ≠ u := fun h ↦ hui h.symm
      simp [hui, hne]
  simp_rw [hterm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Repaired recursive left-sketch step tensor `s_k(β_k, β_{k-1}, x_k)` checking prefix value
equality `(I_{k-1} β_{k-1}, x_k) = I_k β_k` across deduplicated prefix tables `I_{k-1}` and
`I_k`. -/
noncomputable def stepSketch [Zero R] [One R] {k mL mR : ℕ} (hk : k < d)
    (Iprev : Fin mL → PrefixIdx d n k) (Icurr : Fin mR → PrefixIdx d n (k + 1))
    (βcurr : Fin mR) (βprev : Fin mL) (x : Fin (n ⟨k, hk⟩)) : R :=
  have := Classical.decEq (PrefixIdx d n (k + 1))
  if (prefixStepEquiv (n := n) k hk).symm (Iprev βprev, x) = Icurr βcurr then 1 else 0

/-- Definitional expansion of `stepSketch`. -/
theorem stepSketch_def [Zero R] [One R] {k mL mR : ℕ} (hk : k < d)
    (Iprev : Fin mL → PrefixIdx d n k) (Icurr : Fin mR → PrefixIdx d n (k + 1))
    (βcurr : Fin mR) (βprev : Fin mL) (x : Fin (n ⟨k, hk⟩)) :
    stepSketch (R := R) hk Iprev Icurr βcurr βprev x =
      have := Classical.decEq (PrefixIdx d n (k + 1))
      if (prefixStepEquiv (n := n) k hk).symm (Iprev βprev, x) = Icurr βcurr then 1 else 0 := by
  rfl

/-- Evaluation of `stepSketch`. -/
@[simp, grind =] theorem stepSketch_apply [Zero R] [One R] {k mL mR : ℕ} (hk : k < d)
    (Iprev : Fin mL → PrefixIdx d n k) (Icurr : Fin mR → PrefixIdx d n (k + 1))
    (βcurr : Fin mR) (βprev : Fin mL) (x : Fin (n ⟨k, hk⟩)) :
    stepSketch (R := R) hk Iprev Icurr βcurr βprev x =
      have := Classical.decEq (PrefixIdx d n (k + 1))
      if (prefixStepEquiv (n := n) k hk).symm (Iprev βprev, x) = Icurr βcurr then 1 else 0 := by
  rfl

/-- Un-deduplicated recursive step tensor `s_k(β_k, β_{k-1}, x_k)`, indexing both `β_k` and
`β_{k-1}` over `Fin N` and requiring `β_k = β_{k-1}` and `x_k = pivots β_k k`. -/
def stepSketchPaper [Zero R] [One R] {N : ℕ}
    (pivots : Fin N → (q : Fin d) → Fin (n q)) (k : ℕ) (hk : k < d)
    (βcurr βprev : Fin N) (x : Fin (n ⟨k, hk⟩)) : R :=
  if βcurr = βprev ∧ x = pivots βcurr ⟨k, hk⟩ then 1 else 0

/-- Definitional expansion of `stepSketchPaper`. -/
theorem stepSketchPaper_def [Zero R] [One R] {N : ℕ}
    (pivots : Fin N → (q : Fin d) → Fin (n q)) (k : ℕ) (hk : k < d)
    (βcurr βprev : Fin N) (x : Fin (n ⟨k, hk⟩)) :
    stepSketchPaper (R := R) pivots k hk βcurr βprev x =
      if βcurr = βprev ∧ x = pivots βcurr ⟨k, hk⟩ then 1 else 0 := by rfl

/-- Evaluation of `stepSketchPaper`. -/
@[simp, grind =] theorem stepSketchPaper_apply [Zero R] [One R] {N : ℕ}
    (pivots : Fin N → (q : Fin d) → Fin (n q)) (k : ℕ) (hk : k < d)
    (βcurr βprev : Fin N) (x : Fin (n ⟨k, hk⟩)) :
    stepSketchPaper (R := R) pivots k hk βcurr βprev x =
      if βcurr = βprev ∧ x = pivots βcurr ⟨k, hk⟩ then 1 else 0 := by rfl

/-- **Recursive left-sketch composition theorem**: when `Iprev` is injective and `Icurr` is nested
in `Iprev` (each `Icurr β` has prefix in `Set.range Iprev`), contracting `leftSketchMat Iprev`
with `stepSketch` yields `leftSketchMat Icurr`. -/
theorem leftSketchMat_recurrence [Semiring R] {k mL mR : ℕ} (hk : k < d)
    {Iprev : Fin mL → PrefixIdx d n k} {Icurr : Fin mR → PrefixIdx d n (k + 1)}
    (hIprev : Function.Injective Iprev)
    (hnested : ∀ β : Fin mR, (prefixStepEquiv (n := n) k hk (Icurr β)).1 ∈ Set.range Iprev)
    (βcurr : Fin mR) (u : PrefixIdx d n k) (x : Fin (n ⟨k, hk⟩)) :
    (∑ βprev : Fin mL,
      leftSketchMat (R := R) Iprev βprev u * stepSketch (R := R) hk Iprev Icurr βcurr βprev x) =
      leftSketchMat (R := R) Icurr βcurr ((prefixStepEquiv (n := n) k hk).symm (u, x)) := by
  classical
  obtain ⟨β₀, hβ₀⟩ := hnested βcurr
  have hterm : ∀ βprev : Fin mL,
      (leftSketchMat (R := R) Iprev βprev u * stepSketch (R := R) hk Iprev Icurr βcurr βprev x) =
        if βprev = β₀ then
          leftSketchMat (R := R) Icurr βcurr ((prefixStepEquiv (n := n) k hk).symm (u, x))
        else 0 := by
    intro βprev
    by_cases hβ : βprev = β₀
    · subst hβ
      simp only [↓reduceIte, leftSketchMat_apply, stepSketch_apply]
      by_cases hu : Iprev βprev = u
      · rw [hu]
        simp only [↓reduceIte, one_mul]
        by_cases heq : (prefixStepEquiv (n := n) k hk).symm (u, x) = Icurr βcurr
        · rw [ite_eq_left heq, ite_eq_left heq.symm]
        · rw [ite_eq_right heq, ite_eq_right (Ne.symm heq)]
      · rw [ite_eq_right hu, zero_mul]
        have hne : Icurr βcurr ≠ (prefixStepEquiv (n := n) k hk).symm (u, x) := by
          intro h
          have h1 := congrArg (fun z ↦ (prefixStepEquiv (n := n) k hk z).1) h
          simp only [Equiv.apply_symm_apply] at h1
          exact hu (hβ₀.trans h1)
        rw [ite_eq_right hne]
    · have hne_step : (prefixStepEquiv (n := n) k hk).symm (Iprev βprev, x) ≠ Icurr βcurr := by
        intro h
        have h1 := congrArg (fun z ↦ (prefixStepEquiv (n := n) k hk z).1) h
        simp only [Equiv.apply_symm_apply] at h1
        exact hβ (hIprev (h1.trans hβ₀.symm))
      rw [ite_eq_right hβ, stepSketch_apply, ite_eq_right hne_step, mul_zero]
  simp_rw [hterm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **Literal recursive left-sketch composition on raw un-deduplicated pivots**: when no
deduplication is performed (`Iprev = pivotPrefix pivots k` and `Icurr = pivotPrefix pivots (k + 1)`
both indexed over `Fin N`), `stepSketchPaper` satisfies the recursive contraction identity
verbatim. -/
theorem leftSketchMat_recurrence_raw [Semiring R] {N : ℕ}
    (pivots : Fin N → (q : Fin d) → Fin (n q)) (k : ℕ) (hk : k < d)
    (βcurr : Fin N) (u : PrefixIdx d n k) (x : Fin (n ⟨k, hk⟩)) :
    (∑ βprev : Fin N,
      leftSketchMat (R := R) (pivotPrefix pivots k) βprev u *
        stepSketchPaper (R := R) pivots k hk βcurr βprev x) =
      leftSketchMat (R := R) (pivotPrefix pivots (k + 1)) βcurr
        ((prefixStepEquiv (n := n) k hk).symm (u, x)) := by
  classical
  have hterm : ∀ βprev : Fin N,
      (leftSketchMat (R := R) (pivotPrefix pivots k) βprev u *
          stepSketchPaper (R := R) pivots k hk βcurr βprev x) =
        if βprev = βcurr then
          leftSketchMat (R := R) (pivotPrefix pivots (k + 1)) βcurr
            ((prefixStepEquiv (n := n) k hk).symm (u, x))
        else 0 := by
    intro βprev
    by_cases hβ : βprev = βcurr
    · subst hβ
      simp only [↓reduceIte, leftSketchMat_apply, stepSketchPaper_apply]
      have hsplit : (pivotPrefix pivots (k + 1) βprev =
          (prefixStepEquiv (n := n) k hk).symm (u, x)) ↔
          (pivotPrefix pivots k βprev = u ∧ x = pivots βprev ⟨k, hk⟩) := by
        constructor
        · intro h
          have h1 := congrArg (prefixStepEquiv (n := n) k hk) h
          simp only [Equiv.apply_symm_apply] at h1
          exact ⟨congrArg Prod.fst h1, (congrArg Prod.snd h1).symm⟩
        · rintro ⟨hu, hx⟩
          apply (prefixStepEquiv (n := n) k hk).injective
          simp only [Equiv.apply_symm_apply]
          exact Prod.ext hu hx.symm
      by_cases hp : pivotPrefix pivots k βprev = u ∧ x = pivots βprev ⟨k, hk⟩
      · have heq : pivotPrefix pivots (k + 1) βprev =
            (prefixStepEquiv (n := n) k hk).symm (u, x) := hsplit.mpr hp
        simp [hp.1, hp.2, heq]
      · have hne : pivotPrefix pivots (k + 1) βprev ≠
            (prefixStepEquiv (n := n) k hk).symm (u, x) := fun h ↦ hp (hsplit.mp h)
        by_cases hu : pivotPrefix pivots k βprev = u
        · have hx : x ≠ pivots βprev ⟨k, hk⟩ := fun h ↦ hp ⟨hu, h⟩
          simp [hu, hx, hne]
        · simp [hu, hne]
    · have hne' : βcurr ≠ βprev := fun h ↦ hβ h.symm
      simp [hβ, stepSketchPaper_apply, hne']
  simp_rw [hterm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **Counterexample for index-equality step sketch on deduplicated prefixes**: for `d = 3`,
`n = ![2, 2, 2]`, and two distinct pivots `x¹ = (0, 0, 0)` and `x² = (0, 1, 1)`,
`uniquePrefixCount pivots 1 = 1` and `uniquePrefixCount pivots 2 = 2`. Under deduplicated
indexing, the literal index-equality rule `β₂ = β₁` produces an identically zero row at `β₂ = 1`,
breaking `S₂ = S₁ s₂`, whereas `stepSketch` satisfies `leftSketchMat_recurrence` identically. -/
theorem erratum2_recursive_step_dedup_counterexample :
    let d : ℕ := 3
    let n : Fin 3 → ℕ := ![2, 2, 2]
    let pivots : Fin 2 → (q : Fin 3) → Fin (n q) :=
      fun i q ↦ ⟨if i.1 = 0 ∨ q.1 = 0 then 0 else 1, by
        have hq : n q = 2 := by fin_cases q <;> rfl
        rw [hq]; split_ifs <;> omega⟩
    let I₁ : Fin 1 → PrefixIdx d n 1 := fun _ ↦ pivotPrefix pivots 1 0
    let I₂ : Fin 2 → PrefixIdx d n 2 := fun j ↦ pivotPrefix pivots 2 j
    let sPaper : Fin 2 → Fin 1 → Fin (n ⟨1, by decide⟩) → ℝ :=
      fun β₂ β₁ x₂ ↦ if β₂.1 = β₁.1 ∧ x₂ = pivots β₂ ⟨1, by decide⟩ then 1 else 0
    Function.Injective pivots ∧
      uniquePrefixCount pivots 1 = 1 ∧
      uniquePrefixCount pivots 2 = 2 ∧
      (∀ u : PrefixIdx d n 1, ∀ x₂ : Fin (n ⟨1, by decide⟩),
        (∑ β₁ : Fin 1, leftSketchMat (R := ℝ) I₁ β₁ u * sPaper 1 β₁ x₂) = 0) ∧
      (∑ β₁ : Fin 1,
        leftSketchMat (R := ℝ) I₁ β₁ (I₁ 0) * sPaper 1 β₁ (pivots 1 ⟨1, by decide⟩)) ≠
        leftSketchMat (R := ℝ) I₂ 1
          ((prefixStepEquiv (n := n) 1 (by decide)).symm (I₁ 0, pivots 1 ⟨1, by decide⟩)) ∧
      (∀ (β₂ : Fin 2) (u : PrefixIdx d n 1) (x₂ : Fin (n ⟨1, by decide⟩)),
        (∑ β₁ : Fin 1, leftSketchMat (R := ℝ) I₁ β₁ u *
            stepSketch (R := ℝ) (by decide : 1 < 3) I₁ I₂ β₂ β₁ x₂) =
          leftSketchMat (R := ℝ) I₂ β₂
            ((prefixStepEquiv (n := n) 1 (by decide)).symm (u, x₂))) := by
  intro d n pivots I₁ I₂ sPaper
  have hpivots_inj : Function.Injective pivots := by
    intro i j hij
    have h1 := congrArg (fun z ↦ (z ⟨1, by decide⟩).1) hij
    fin_cases i <;> fin_cases j
    · rfl
    · simp [pivots] at h1
    · simp [pivots] at h1
    · rfl
  have hcard1 : uniquePrefixCount pivots 1 = 1 := by
    let dec := Classical.decEq (PrefixIdx d n 1)
    have himg : @Finset.image (Fin 2) (PrefixIdx d n 1) dec
        (pivotPrefix pivots 1) Finset.univ = {pivotPrefix pivots 1 0} := by
      ext u
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩
        funext ⟨q, hq⟩
        have hq0 : q = ⟨0, by decide⟩ := Fin.ext (show q.1 = 0 by omega)
        subst hq0
        fin_cases i <;> rfl
      · rintro rfl; exact ⟨0, rfl⟩
    exact (congrArg Finset.card himg).trans (Finset.card_singleton _)
  have hcard2 : uniquePrefixCount pivots 2 = 2 := by
    let dec := Classical.decEq (PrefixIdx d n 2)
    have hne : pivotPrefix pivots 2 0 ≠ pivotPrefix pivots 2 1 := by
      intro h
      have hv := congrArg (fun z ↦ (z ⟨⟨1, by decide⟩, by decide⟩).1) h
      simp [pivots] at hv
    have himg : @Finset.image (Fin 2) (PrefixIdx d n 2) dec
        (pivotPrefix pivots 2) Finset.univ =
        {pivotPrefix pivots 2 0, pivotPrefix pivots 2 1} := by
      ext u
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp
      · rintro (rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]
    exact (congrArg Finset.card himg).trans (Finset.card_pair hne)
  have hzero : ∀ u x₂, (∑ β₁ : Fin 1, leftSketchMat (R := ℝ) I₁ β₁ u * sPaper 1 β₁ x₂) = 0 := by
    intro u x₂
    rw [Fin.sum_univ_one]
    simp [sPaper]
  have hneq : (∑ β₁ : Fin 1,
      leftSketchMat (R := ℝ) I₁ β₁ (I₁ 0) * sPaper 1 β₁ (pivots 1 ⟨1, by decide⟩)) ≠
      leftSketchMat (R := ℝ) I₂ 1
        ((prefixStepEquiv (n := n) 1 (by decide)).symm (I₁ 0, pivots 1 ⟨1, by decide⟩)) := by
    rw [hzero]
    have heq : I₂ 1 =
        (prefixStepEquiv (n := n) 1 (by decide)).symm (I₁ 0, pivots 1 ⟨1, by decide⟩) := by
      apply (prefixStepEquiv (n := n) 1 (by decide)).injective
      simp only [Equiv.apply_symm_apply]
      refine Prod.ext (funext fun ⟨q, hq⟩ ↦ ?_) rfl
      have hq0 : q = ⟨0, by decide⟩ := Fin.ext (show q.1 = 0 by omega)
      subst hq0
      rfl
    rw [leftSketchMat_apply]
    simp only [heq, ↓reduceIte]
    exact zero_ne_one
  have hI₁_inj : Function.Injective I₁ := fun a b _ ↦ Subsingleton.elim a b
  have hnested : ∀ β₂ : Fin 2,
      (prefixStepEquiv (n := n) 1 (by decide) (I₂ β₂)).1 ∈ Set.range I₁ := by
    intro β₂
    refine ⟨0, funext fun ⟨q, hq⟩ ↦ ?_⟩
    have hq0 : q = ⟨0, by decide⟩ := Fin.ext (show q.1 = 0 by omega)
    subst hq0
    fin_cases β₂ <;> rfl
  exact ⟨hpivots_inj, hcard1, hcard2, hzero, hneq, fun β₂ u x₂ ↦
    leftSketchMat_recurrence (by decide : 1 < 3) hI₁_inj hnested β₂ u x₂⟩

end Sketches

/-! ### 3. Sketched CDEs, Frobenius least-squares solving, and exact recovery -/

section SketchedCDEs

variable {d : ℕ} {n : Fin d → ℕ} {R : Type*}

/-- Subsampled core tensor `\bar{Φ}_k(β_{k-1}, x_k, η_k) = f(I β_{k-1}, x_k, J η_k)` formed by
evaluating `f` at prefix pivots `I : Fin mL → PrefixIdx d n k`, mode coordinate `x_k`, and suffix
pivots `J : Fin mR → SuffixIdx d n (k + 1)`. -/
def barPhi {k mL mR : ℕ} (hk : k < d) (f : ((q : Fin d) → Fin (n q)) → R)
    (I : Fin mL → PrefixIdx d n k) (J : Fin mR → SuffixIdx d n (k + 1)) :
    Fin mL → Fin (n ⟨k, hk⟩) → Fin mR → R :=
  fun β x η ↦ f (spliceIdx (k + 1) ((prefixStepEquiv (n := n) k hk).symm (I β, x)) (J η))

/-- Definitional expansion of `barPhi`. -/
theorem barPhi_def {k mL mR : ℕ} (hk : k < d) (f : ((q : Fin d) → Fin (n q)) → R)
    (I : Fin mL → PrefixIdx d n k) (J : Fin mR → SuffixIdx d n (k + 1)) :
    barPhi hk f I J = fun β x η ↦
      f (spliceIdx (k + 1) ((prefixStepEquiv (n := n) k hk).symm (I β, x)) (J η)) := by rfl

/-- Entrywise evaluation of `barPhi`. -/
@[simp, grind =] theorem barPhi_apply {k mL mR : ℕ} (hk : k < d)
    (f : ((q : Fin d) → Fin (n q)) → R)
    (I : Fin mL → PrefixIdx d n k) (J : Fin mR → SuffixIdx d n (k + 1))
    (β : Fin mL) (x : Fin (n ⟨k, hk⟩)) (η : Fin mR) :
    barPhi hk f I J β x η =
      f (spliceIdx (k + 1) ((prefixStepEquiv (n := n) k hk).symm (I β, x)) (J η)) := by rfl

/-- **Sketching reduction identity**: contracting `leftSketchMat I`, `prefixUnfolding f (k + 1)`,
and `rightProjMat J` reduces to direct pivot evaluation `barPhi hk f I J`. -/
theorem barPhi_eq_sketch_contraction [Semiring R] {k mL mR : ℕ} (hk : k < d)
    (f : ((q : Fin d) → Fin (n q)) → R)
    (I : Fin mL → PrefixIdx d n k) (J : Fin mR → SuffixIdx d n (k + 1))
    (β : Fin mL) (x : Fin (n ⟨k, hk⟩)) (η : Fin mR) :
    (∑ u : PrefixIdx d n k, ∑ v : SuffixIdx d n (k + 1),
      leftSketchMat (R := R) I β u *
        prefixUnfolding f (k + 1) ((prefixStepEquiv (n := n) k hk).symm (u, x)) v *
        rightProjMat (R := R) J v η) =
      barPhi hk f I J β x η := by
  classical
  have hinner : ∀ u : PrefixIdx d n k,
      (∑ v : SuffixIdx d n (k + 1),
        leftSketchMat (R := R) I β u *
          prefixUnfolding f (k + 1) ((prefixStepEquiv (n := n) k hk).symm (u, x)) v *
          rightProjMat (R := R) J v η) =
        ∑ v : SuffixIdx d n (k + 1),
          if v = J η then
            leftSketchMat (R := R) I β u *
              prefixUnfolding f (k + 1) ((prefixStepEquiv (n := n) k hk).symm (u, x)) (J η)
          else 0 := fun u ↦ Finset.sum_congr rfl fun v _ ↦ by
    by_cases hv : v = J η
    · subst hv; simp [rightProjMat_apply]
    · simp [rightProjMat_apply, hv]
  simp_rw [hinner]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have houter : ∀ u : PrefixIdx d n k,
      (leftSketchMat (R := R) I β u *
          prefixUnfolding f (k + 1) ((prefixStepEquiv (n := n) k hk).symm (u, x)) (J η)) =
        if u = I β then
          prefixUnfolding f (k + 1) ((prefixStepEquiv (n := n) k hk).symm (I β, x)) (J η)
        else 0 := fun u ↦ by
    by_cases hu : u = I β
    · subst hu; simp [leftSketchMat_apply]
    · have hne : I β ≠ u := fun h ↦ hu h.symm
      simp [leftSketchMat_apply, hu, hne]
  simp_rw [houter]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rfl

/-- Right-sketched core tensor `\widetilde{Φ}_k(β_{k-1}, x_k, γ_k) = \bar{Φ}_k(β_{k-1}, x_k, ·)
U_{k+1}` obtained by multiplying `barPhi` on the right by `U : Matrix (Fin mR) (Fin p) R`. -/
def tildePhi [Semiring R] {k mL mR p : ℕ} (hk : k < d) (f : ((q : Fin d) → Fin (n q)) → R)
    (I : Fin mL → PrefixIdx d n k) (J : Fin mR → SuffixIdx d n (k + 1))
    (U : Matrix (Fin mR) (Fin p) R) (β : Fin mL) (x : Fin (n ⟨k, hk⟩)) (γ : Fin p) : R :=
  ∑ η : Fin mR, barPhi hk f I J β x η * U η γ

/-- Definitional expansion of `tildePhi`. -/
theorem tildePhi_def [Semiring R] {k mL mR p : ℕ} (hk : k < d)
    (f : ((q : Fin d) → Fin (n q)) → R)
    (I : Fin mL → PrefixIdx d n k) (J : Fin mR → SuffixIdx d n (k + 1))
    (U : Matrix (Fin mR) (Fin p) R) (β : Fin mL) (x : Fin (n ⟨k, hk⟩)) (γ : Fin p) :
    tildePhi hk f I J U β x γ = ∑ η : Fin mR, barPhi hk f I J β x η * U η γ := by rfl

/-- Entrywise evaluation of `tildePhi`. -/
@[simp, grind =] theorem tildePhi_apply [Semiring R] {k mL mR p : ℕ} (hk : k < d)
    (f : ((q : Fin d) → Fin (n q)) → R)
    (I : Fin mL → PrefixIdx d n k) (J : Fin mR → SuffixIdx d n (k + 1))
    (U : Matrix (Fin mR) (Fin p) R) (β : Fin mL) (x : Fin (n ⟨k, hk⟩)) (γ : Fin p) :
    tildePhi hk f I J U β x γ = ∑ η : Fin mR, barPhi hk f I J β x η * U η γ := by rfl

/-- **Full sketching contraction identity**: `tildePhi` equals contracting `leftSketchMat I`, the
`(k + 1)`-st unfolding of `f`, and `rightSketchMat J U`. -/
theorem tildePhi_eq_sketch_contraction [CommSemiring R] {k mL mR p : ℕ} (hk : k < d)
    (f : ((q : Fin d) → Fin (n q)) → R)
    (I : Fin mL → PrefixIdx d n k) (J : Fin mR → SuffixIdx d n (k + 1))
    (U : Matrix (Fin mR) (Fin p) R) (β : Fin mL) (x : Fin (n ⟨k, hk⟩)) (γ : Fin p) :
    (∑ u : PrefixIdx d n k, ∑ v : SuffixIdx d n (k + 1),
      leftSketchMat (R := R) I β u *
        prefixUnfolding f (k + 1) ((prefixStepEquiv (n := n) k hk).symm (u, x)) v *
        rightSketchMat J U v γ) =
      tildePhi hk f I J U β x γ := by
  simp only [rightSketchMat_apply, Finset.mul_sum, tildePhi_apply]
  have hswap : ∀ u : PrefixIdx d n k,
      (∑ v : SuffixIdx d n (k + 1), ∑ η : Fin mR,
        leftSketchMat (R := R) I β u *
          prefixUnfolding f (k + 1) ((prefixStepEquiv (n := n) k hk).symm (u, x)) v *
          (rightProjMat (R := R) J v η * U η γ)) =
      ∑ η : Fin mR, ∑ v : SuffixIdx d n (k + 1),
        leftSketchMat (R := R) I β u *
          prefixUnfolding f (k + 1) ((prefixStepEquiv (n := n) k hk).symm (u, x)) v *
          (rightProjMat (R := R) J v η * U η γ) := fun _ ↦ Finset.sum_comm
  simp_rw [hswap]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  rw [← barPhi_eq_sketch_contraction (R := R) hk f I J β x η, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ ↦ by ring

/-- **Trimming factorization (`M.rank ≤ rK`)**: any matrix `M : Matrix (Fin m) (Fin q) K` over a
field `K` with `M.rank ≤ rK` factors as `M = B * C` with `B : Matrix (Fin m) (Fin rK) K`,
`C : Matrix (Fin rK) (Fin q) K`, and `LinearMap.range B.mulVecLin = LinearMap.range M.mulVecLin`
(obtained by zero-padding an exact-rank factorization when `M.rank < rK`). -/
theorem exists_trimming_factorization_of_rank_le {K : Type*} [Field K] {m q rK : ℕ}
    (M : Matrix (Fin m) (Fin q) K) (hr : M.rank ≤ rK) :
    ∃ (B : Matrix (Fin m) (Fin rK) K) (C : Matrix (Fin rK) (Fin q) K),
      M = B * C ∧ LinearMap.range B.mulVecLin = LinearMap.range M.mulVecLin := by
  obtain ⟨L, R, hM⟩ := M.exists_eq_mul_fin_rank
  have hLrange : LinearMap.range L.mulVecLin = LinearMap.range M.mulVecLin :=
    Matrix.range_left_factor_eq (Fintype.card_fin M.rank).symm hM
  let B : Matrix (Fin m) (Fin rK) K :=
    Matrix.of fun i α ↦ if h : α.1 < M.rank then L i ⟨α.1, h⟩ else 0
  let C : Matrix (Fin rK) (Fin q) K :=
    Matrix.of fun α j ↦ if h : α.1 < M.rank then R ⟨α.1, h⟩ j else 0
  have hsplit : ∀ (f : Fin M.rank → K) (g : Fin rK → K),
      (∀ α : Fin M.rank, g (Fin.castLE hr α) = f α) →
      (∀ α : Fin rK, ¬ α.1 < M.rank → g α = 0) →
      ∑ α : Fin rK, g α = ∑ α : Fin M.rank, f α := by
    intro f g hfg hzero
    have heq : (∑ α : Fin rK, g α) =
        ∑ α : Fin (M.rank + (rK - M.rank)), g (finCongr (Nat.add_sub_of_le hr) α) :=
      (Fintype.sum_equiv (finCongr (Nat.add_sub_of_le hr).symm) _ _ fun _ ↦ rfl)
    rw [heq, Fin.sum_univ_add]
    have h1 : (∑ α : Fin M.rank,
        g (finCongr (Nat.add_sub_of_le hr) (Fin.castAdd (rK - M.rank) α))) =
        ∑ α : Fin M.rank, f α :=
      Finset.sum_congr rfl fun α _ ↦ by
        have hcast : finCongr (Nat.add_sub_of_le hr) (Fin.castAdd (rK - M.rank) α) =
            Fin.castLE hr α := Fin.ext rfl
        rw [hcast, hfg α]
    have h2 : (∑ α : Fin (rK - M.rank),
        g (finCongr (Nat.add_sub_of_le hr) (Fin.natAdd M.rank α))) = 0 :=
      Finset.sum_eq_zero fun α _ ↦ hzero _ (by simp)
    rw [h1, h2, add_zero]
  have hBC : B * C = L * R := by
    ext i j
    simp only [Matrix.mul_apply, B, C, Matrix.of_apply]
    refine hsplit (fun α ↦ L i α * R α j)
      (fun α ↦ (if h : α.1 < M.rank then L i ⟨α.1, h⟩ else 0) *
        (if h : α.1 < M.rank then R ⟨α.1, h⟩ j else 0))
      (fun α ↦ by simp [α.2]) (fun α hnot ↦ by simp [hnot])
  refine ⟨B, C, hM.trans hBC.symm, le_antisymm ?_ ?_⟩
  · rintro _ ⟨v, rfl⟩
    rw [← hLrange]
    refine ⟨fun α ↦ v (Fin.castLE hr α), ?_⟩
    funext i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, B, Matrix.of_apply]
    exact (hsplit (fun α ↦ L i α * v (Fin.castLE hr α))
      (fun α ↦ (if h : α.1 < M.rank then L i ⟨α.1, h⟩ else 0) * v α)
      (fun α ↦ by simp [α.2]) (fun α hnot ↦ by simp [hnot])).symm
  · rw [hM, ← hBC, Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _

/-- **Exact-rank trimming factorization (`M.rank = rK`)**: when `M : Matrix (Fin m) (Fin q) K`
has exact rank `M.rank = rK`, `M = B * C` for `B : Matrix (Fin m) (Fin rK) K` and
`C : Matrix (Fin rK) (Fin q) K`, where `B` spans the column space of `M` and has full column
rank (`Function.Injective B.mulVec`). -/
theorem exists_trimming_factorization_of_rank_eq {K : Type*} [Field K] {m q rK : ℕ}
    (M : Matrix (Fin m) (Fin q) K) (hr : M.rank = rK) :
    ∃ (B : Matrix (Fin m) (Fin rK) K) (C : Matrix (Fin rK) (Fin q) K),
      M = B * C ∧
      LinearMap.range B.mulVecLin = LinearMap.range M.mulVecLin ∧
      Function.Injective B.mulVec := by
  subst hr
  obtain ⟨B, C, hM⟩ := M.exists_eq_mul_fin_rank
  have hrange : LinearMap.range B.mulVecLin = LinearMap.range M.mulVecLin :=
    Matrix.range_left_factor_eq (Fintype.card_fin M.rank).symm hM
  have hBrank : B.rank = Fintype.card (Fin M.rank) :=
    Matrix.rank_left_factor_eq (Fintype.card_fin M.rank).symm hM
  exact ⟨B, C, hM, hrange, (Matrix.rank_eq_card_iff_mulVec_injective B).mp hBrank⟩

/-- System-forming contraction `A_k(β_k, α_k) = ∑_{β_{k-1}, x_k} s_k(β_k, β_{k-1}, x_k) *
B_k(β_{k-1}, x_k, α_k)`. -/
def systemMat [Semiring R] {mL mR dim rK : ℕ}
    (s : Fin mR → Fin mL → Fin dim → R) (B : Fin mL → Fin dim → Fin rK → R) :
    Matrix (Fin mR) (Fin rK) R :=
  Matrix.of fun βcurr α ↦ ∑ βprev : Fin mL, ∑ x : Fin dim, s βcurr βprev x * B βprev x α

/-- Definitional expansion of `systemMat`. -/
theorem systemMat_def [Semiring R] {mL mR dim rK : ℕ}
    (s : Fin mR → Fin mL → Fin dim → R) (B : Fin mL → Fin dim → Fin rK → R) :
    systemMat s B = Matrix.of fun βcurr α ↦
      ∑ βprev : Fin mL, ∑ x : Fin dim, s βcurr βprev x * B βprev x α := by rfl

/-- Entrywise evaluation of `systemMat`. -/
@[simp, grind =] theorem systemMat_apply [Semiring R] {mL mR dim rK : ℕ}
    (s : Fin mR → Fin mL → Fin dim → R) (B : Fin mL → Fin dim → Fin rK → R)
    (βcurr : Fin mR) (α : Fin rK) :
    systemMat s B βcurr α = ∑ βprev : Fin mL, ∑ x : Fin dim, s βcurr βprev x * B βprev x α := by
  rfl

/-- **SystemForming identity**: if `B` equals `leftSketchMat Iprev * Φ_{k+1}` and `Iprev` is
injective with `Icurr` nested in `Iprev`, then `systemMat (stepSketch hk Iprev Icurr) B` equals
`leftSketchMat Icurr * Φ_{k+1}`. -/
theorem systemMat_eq_leftSketchMat_mul [CommSemiring R] {k mL mR rK : ℕ} (hk : k < d)
    {Iprev : Fin mL → PrefixIdx d n k} {Icurr : Fin mR → PrefixIdx d n (k + 1)}
    (hIprev : Function.Injective Iprev)
    (hnested : ∀ β : Fin mR, (prefixStepEquiv (n := n) k hk (Icurr β)).1 ∈ Set.range Iprev)
    (Φnext : Matrix (PrefixIdx d n (k + 1)) (Fin rK) R)
    (B : Fin mL → Fin (n ⟨k, hk⟩) → Fin rK → R)
    (hB : ∀ βprev x α, B βprev x α =
      ∑ u : PrefixIdx d n k,
        leftSketchMat (R := R) Iprev βprev u *
          Φnext ((prefixStepEquiv (n := n) k hk).symm (u, x)) α) :
    systemMat (stepSketch (R := R) hk Iprev Icurr) B = leftSketchMat (R := R) Icurr * Φnext := by
  ext βcurr α
  simp only [systemMat_apply, Matrix.mul_apply]
  calc ∑ βprev : Fin mL, ∑ x : Fin (n ⟨k, hk⟩),
        stepSketch (R := R) hk Iprev Icurr βcurr βprev x * B βprev x α
      = ∑ x : Fin (n ⟨k, hk⟩), ∑ u : PrefixIdx d n k,
          (∑ βprev : Fin mL,
            leftSketchMat (R := R) Iprev βprev u *
              stepSketch (R := R) hk Iprev Icurr βcurr βprev x) *
            Φnext ((prefixStepEquiv (n := n) k hk).symm (u, x)) α := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          have hsum : ∀ βprev : Fin mL,
              stepSketch (R := R) hk Iprev Icurr βcurr βprev x * B βprev x α =
                ∑ u : PrefixIdx d n k,
                  (leftSketchMat (R := R) Iprev βprev u *
                    stepSketch (R := R) hk Iprev Icurr βcurr βprev x) *
                    Φnext ((prefixStepEquiv (n := n) k hk).symm (u, x)) α := by
            intro βprev
            rw [hB βprev x α, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ ↦ by ring
          simp_rw [hsum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.sum_mul]
    _ = ∑ x : Fin (n ⟨k, hk⟩), ∑ u : PrefixIdx d n k,
          leftSketchMat (R := R) Icurr βcurr ((prefixStepEquiv (n := n) k hk).symm (u, x)) *
            Φnext ((prefixStepEquiv (n := n) k hk).symm (u, x)) α := by
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
          rw [leftSketchMat_recurrence hk hIprev hnested βcurr u x]
    _ = ∑ u' : PrefixIdx d n (k + 1), leftSketchMat (R := R) Icurr βcurr u' * Φnext u' α := by
          rw [← Fintype.sum_equiv (prefixStepEquiv (n := n) k hk).symm _
            (fun u' ↦ leftSketchMat (R := R) Icurr βcurr u' * Φnext u' α) (fun _ ↦ rfl),
            Fintype.sum_prod_type]
          exact Finset.sum_comm

/-- Left-sketched core equation predicate (`SatisfiesSketchedCDE`) for a TT decomposition `G`
against system matrices `A k` (`0 < k < d`), right-hand core blocks `B1`, `Bmid`, `Blast`. -/
def SatisfiesSketchedCDE [Semiring R] (hd : 2 ≤ d) (r : Fin (d + 1) → ℕ) (hr0 : r 0 = 1)
    (hrd : r (Fin.last d) = 1) (m : (k : ℕ) → 0 < k → k < d → ℕ)
    (A : (k : ℕ) → (hk0 : 0 < k) → (hkd : k < d) →
      Matrix (Fin (m k hk0 hkd)) (Fin (r ⟨k, Nat.lt_succ_of_le hkd.le⟩)) R)
    (B1 : Fin (n ⟨0, by omega⟩) → Fin (r ⟨1, by omega⟩) → R)
    (Bmid : (k : ℕ) → (hk0 : 0 < k) → (hk1 : k + 1 < d) →
      Fin (m k hk0 (by omega)) → Fin (n ⟨k, by omega⟩) → Fin (r ⟨k + 1, by omega⟩) → R)
    (Blast : Fin (m (d - 1) (by omega) (by omega)) → Fin (n ⟨d - 1, by omega⟩) → R)
    (G : TTDecomposition d n r R) : Prop :=
  (∀ (x : Fin (n ⟨0, by omega⟩)) (α : Fin (r ⟨1, by omega⟩)),
    G.cores ⟨0, by omega⟩ ⟨0, hr0.symm ▸ Nat.zero_lt_one⟩ x α = B1 x α) ∧
  (∀ (k : ℕ) (hk0 : 0 < k) (hk1 : k + 1 < d)
    (x : Fin (n ⟨k, by omega⟩)) (α : Fin (r ⟨k + 1, by omega⟩)),
    (A k hk0 (by omega)).mulVec (fun γ ↦ G.cores ⟨k, by omega⟩ γ x α) =
      fun β ↦ Bmid k hk0 hk1 β x α) ∧
  (∀ (x : Fin (n ⟨d - 1, by omega⟩)),
    (A (d - 1) (by omega) (by omega)).mulVec
      (fun γ ↦ G.cores ⟨d - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ γ x
        ⟨0, by
          have hlast : (⟨d - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ : Fin d).succ =
              Fin.last d := Fin.ext (show d - 1 + 1 = d by omega)
          rw [hlast, hrd]; exact Nat.zero_lt_one⟩) =
      fun β ↦ Blast β x)

/-- Definitional expansion of `SatisfiesSketchedCDE`. -/
theorem satisfiesSketchedCDE_def [Semiring R] (hd : 2 ≤ d) (r : Fin (d + 1) → ℕ) (hr0 : r 0 = 1)
    (hrd : r (Fin.last d) = 1) (m : (k : ℕ) → 0 < k → k < d → ℕ)
    (A : (k : ℕ) → (hk0 : 0 < k) → (hkd : k < d) →
      Matrix (Fin (m k hk0 hkd)) (Fin (r ⟨k, Nat.lt_succ_of_le hkd.le⟩)) R)
    (B1 : Fin (n ⟨0, by omega⟩) → Fin (r ⟨1, by omega⟩) → R)
    (Bmid : (k : ℕ) → (hk0 : 0 < k) → (hk1 : k + 1 < d) →
      Fin (m k hk0 (by omega)) → Fin (n ⟨k, by omega⟩) → Fin (r ⟨k + 1, by omega⟩) → R)
    (Blast : Fin (m (d - 1) (by omega) (by omega)) → Fin (n ⟨d - 1, by omega⟩) → R)
    (G : TTDecomposition d n r R) :
    SatisfiesSketchedCDE hd r hr0 hrd m A B1 Bmid Blast G ↔
      (∀ (x : Fin (n ⟨0, by omega⟩)) (α : Fin (r ⟨1, by omega⟩)),
        G.cores ⟨0, by omega⟩ ⟨0, hr0.symm ▸ Nat.zero_lt_one⟩ x α = B1 x α) ∧
      (∀ (k : ℕ) (hk0 : 0 < k) (hk1 : k + 1 < d)
        (x : Fin (n ⟨k, by omega⟩)) (α : Fin (r ⟨k + 1, by omega⟩)),
        (A k hk0 (by omega)).mulVec (fun γ ↦ G.cores ⟨k, by omega⟩ γ x α) =
          fun β ↦ Bmid k hk0 hk1 β x α) ∧
      (∀ (x : Fin (n ⟨d - 1, by omega⟩)),
        (A (d - 1) (by omega) (by omega)).mulVec
          (fun γ ↦ G.cores ⟨d - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ γ x
            ⟨0, by
              have hlast : (⟨d - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ : Fin d).succ =
                   Fin.last d := Fin.ext (show d - 1 + 1 = d by omega)
              rw [hlast, hrd]; exact Nat.zero_lt_one⟩) =
          fun β ↦ Blast β x) := Iff.rfl

/-- Characterization of `SatisfiesSketchedCDE`. -/
@[simp, grind =] theorem satisfiesSketchedCDE_iff [Semiring R] (hd : 2 ≤ d)
    (r : Fin (d + 1) → ℕ) (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1)
    (m : (k : ℕ) → 0 < k → k < d → ℕ)
    (A : (k : ℕ) → (hk0 : 0 < k) → (hkd : k < d) →
      Matrix (Fin (m k hk0 hkd)) (Fin (r ⟨k, Nat.lt_succ_of_le hkd.le⟩)) R)
    (B1 : Fin (n ⟨0, by omega⟩) → Fin (r ⟨1, by omega⟩) → R)
    (Bmid : (k : ℕ) → (hk0 : 0 < k) → (hk1 : k + 1 < d) →
      Fin (m k hk0 (by omega)) → Fin (n ⟨k, by omega⟩) → Fin (r ⟨k + 1, by omega⟩) → R)
    (Blast : Fin (m (d - 1) (by omega) (by omega)) → Fin (n ⟨d - 1, by omega⟩) → R)
    (G : TTDecomposition d n r R) :
    SatisfiesSketchedCDE hd r hr0 hrd m A B1 Bmid Blast G ↔
      (∀ (x : Fin (n ⟨0, by omega⟩)) (α : Fin (r ⟨1, by omega⟩)),
        G.cores ⟨0, by omega⟩ ⟨0, hr0.symm ▸ Nat.zero_lt_one⟩ x α = B1 x α) ∧
      (∀ (k : ℕ) (hk0 : 0 < k) (hk1 : k + 1 < d)
        (x : Fin (n ⟨k, by omega⟩)) (α : Fin (r ⟨k + 1, by omega⟩)),
        (A k hk0 (by omega)).mulVec (fun γ ↦ G.cores ⟨k, by omega⟩ γ x α) =
          fun β ↦ Bmid k hk0 hk1 β x α) ∧
      (∀ (x : Fin (n ⟨d - 1, by omega⟩)),
        (A (d - 1) (by omega) (by omega)).mulVec
          (fun γ ↦ G.cores ⟨d - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ γ x
            ⟨0, by
              have hlast : (⟨d - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ : Fin d).succ =
                  Fin.last d := Fin.ext (show d - 1 + 1 = d by omega)
              rw [hlast, hrd]; exact Nat.zero_lt_one⟩) =
          fun β ↦ Blast β x) := Iff.rfl

/-- Frobenius matrix least-squares minimizer predicate over `ℝ`: `‖A * M - B‖_F ≤ ‖A * N - B‖_F`
for every `N`. -/
def IsLeastSquaresMatSol {m₁ m₂ : ℕ} {colT : Type*} [Fintype colT]
    (A : Matrix (Fin m₁) (Fin m₂) ℝ) (B : Matrix (Fin m₁) colT ℝ)
    (M : Matrix (Fin m₂) colT ℝ) : Prop :=
  ∀ N : Matrix (Fin m₂) colT ℝ, ‖A * M - B‖ ≤ ‖A * N - B‖

/-- Definitional expansion of `IsLeastSquaresMatSol`. -/
theorem isLeastSquaresMatSol_def {m₁ m₂ : ℕ} {colT : Type*} [Fintype colT]
    (A : Matrix (Fin m₁) (Fin m₂) ℝ) (B : Matrix (Fin m₁) colT ℝ)
    (M : Matrix (Fin m₂) colT ℝ) :
    IsLeastSquaresMatSol A B M ↔
      ∀ N : Matrix (Fin m₂) colT ℝ, ‖A * M - B‖ ≤ ‖A * N - B‖ := Iff.rfl

/-- Characterization of `IsLeastSquaresMatSol`. -/
@[simp, grind =] theorem isLeastSquaresMatSol_iff {m₁ m₂ : ℕ} {colT : Type*} [Fintype colT]
    (A : Matrix (Fin m₁) (Fin m₂) ℝ) (B : Matrix (Fin m₁) colT ℝ)
    (M : Matrix (Fin m₂) colT ℝ) :
    IsLeastSquaresMatSol A B M ↔
      ∀ N : Matrix (Fin m₂) colT ℝ, ‖A * M - B‖ ≤ ‖A * N - B‖ := Iff.rfl

/-- For a full-column-rank real matrix `A` (`Function.Injective A.mulVec`), the Gram matrix `Aᵀ * A`
has unit determinant. -/
theorem isUnit_det_transpose_mul_self_of_mulVec_injective {m₁ m₂ : ℕ}
    {A : Matrix (Fin m₁) (Fin m₂) ℝ} (hA : Function.Injective A.mulVec) :
    IsUnit (Aᵀ * A).det := by
  have hinj : Function.Injective (Aᵀ * A).mulVec := fun x y hxy ↦ by
    have h0 : (Aᵀ * A) *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
    have hquad : (x - y) ⬝ᵥ ((Aᵀ * A) *ᵥ (x - y)) = 0 := by rw [h0, dotProduct_zero]
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at hquad
    have hAx : A *ᵥ (x - y) = 0 := funext fun i ↦ mul_self_eq_zero.mp <|
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg _).mp
        hquad i (Finset.mem_univ i)
    exact sub_eq_zero.mp (hA (by simpa [Matrix.mulVec_sub] using hAx))
  exact (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)

/-- For a full-column-rank real matrix `A`, `M` is a Frobenius matrix least-squares minimizer
for `(A, B)` if and only if `M = (Aᵀ * A)⁻¹ * Aᵀ * B`. -/
theorem isLeastSquaresMatSol_iff_eq_normal_inv_mul {m₁ m₂ : ℕ} {colT : Type*} [Fintype colT]
    {A : Matrix (Fin m₁) (Fin m₂) ℝ} (hA : Function.Injective A.mulVec)
    {B : Matrix (Fin m₁) colT ℝ} {M : Matrix (Fin m₂) colT ℝ} :
    IsLeastSquaresMatSol A B M ↔ M = (Aᵀ * A)⁻¹ * Aᵀ * B := by
  have hdet : IsUnit (Aᵀ * A).det := isUnit_det_transpose_mul_self_of_mulVec_injective hA
  have hnormal_id : Aᵀ * (A * ((Aᵀ * A)⁻¹ * Aᵀ * B) - B) = 0 := by
    rw [Matrix.mul_sub]
    have h1 : Aᵀ * (A * ((Aᵀ * A)⁻¹ * Aᵀ * B)) = Aᵀ * B := by
      calc Aᵀ * (A * ((Aᵀ * A)⁻¹ * Aᵀ * B))
          = ((Aᵀ * A) * (Aᵀ * A)⁻¹) * (Aᵀ * B) := by simp only [Matrix.mul_assoc]
        _ = Aᵀ * B := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
    rw [h1, sub_self]
  let M₀ : Matrix (Fin m₂) colT ℝ := (Aᵀ * A)⁻¹ * Aᵀ * B
  have hpyth : ∀ N : Matrix (Fin m₂) colT ℝ,
      ‖A * N - B‖ ^ 2 = ‖A * M₀ - B‖ ^ 2 + ‖A * (N - M₀)‖ ^ 2 := fun N ↦ by
    have hdiff : A * N - B = (A * M₀ - B) + A * (N - M₀) := by rw [Matrix.mul_sub]; abel
    have horth : inner ℝ (A * M₀ - B) (A * (N - M₀)) = 0 := by
      rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        Matrix.conjTranspose_eq_transpose_of_trivial]
      have htr : (A * M₀ - B)ᵀ * (A * (N - M₀)) = (Aᵀ * (A * M₀ - B))ᵀ * (N - M₀) := by
        simp [Matrix.transpose_mul, Matrix.mul_assoc]
      rw [htr, hnormal_id, Matrix.transpose_zero, Matrix.zero_mul, Matrix.trace_zero]
    rw [hdiff, sq, sq, sq,
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℝ) _ _ horth]
  refine ⟨fun hM ↦ ?_, fun h N ↦ h ▸ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by rw [hpyth N]; exact le_add_of_nonneg_right (sq_nonneg _))⟩
  have hle : ‖A * M - B‖ ^ 2 ≤ ‖A * M₀ - B‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hM M₀) 2
  rw [hpyth M] at hle
  have hAM0 : A * (M - M₀) = 0 := norm_eq_zero.mp (le_antisymm (by
    have hsq0 : ‖A * (M - M₀)‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖A * (M - M₀)‖]
    nlinarith [sq_eq_zero_iff.mp hsq0, norm_nonneg (A * (M - M₀))]) (norm_nonneg _))
  ext i j
  have hcol0 : (M - M₀).col j = 0 :=
    hA (by rw [← Matrix.col_mul_eq_mulVec_col, hAM0, Matrix.mulVec_zero]; ext k; simp)
  simpa [Matrix.col_apply, sub_eq_zero] using congrFun hcol0 i

/-- If `A * M = B` and `A.mulVec` is injective over `ℝ`, then `M = (Aᵀ * A)⁻¹ * Aᵀ * B` is the
unique Frobenius matrix least-squares minimizer. -/
theorem eq_normal_inv_mul_of_mul_eq {m₁ m₂ : ℕ} {colT : Type*} [Fintype colT]
    {A : Matrix (Fin m₁) (Fin m₂) ℝ} (hA : Function.Injective A.mulVec)
    {B : Matrix (Fin m₁) colT ℝ} {M : Matrix (Fin m₂) colT ℝ} (h : A * M = B) :
    M = (Aᵀ * A)⁻¹ * Aᵀ * B ∧ IsLeastSquaresMatSol A B M := by
  have hls : IsLeastSquaresMatSol A B M := fun _ ↦ by
    rw [h, sub_self, norm_zero]
    exact norm_nonneg _
  exact ⟨(isLeastSquaresMatSol_iff_eq_normal_inv_mul hA).mp hls, hls⟩

/-- **Uniqueness helper for `SatisfiesSketchedCDE`** when every `A k` has injective `mulVec`. -/
private lemma eq_of_satisfiesSketchedCDE {hd : 2 ≤ d} {r : Fin (d + 1) → ℕ}
    {hr0 : r 0 = 1} {hrd : r (Fin.last d) = 1} {m : (k : ℕ) → 0 < k → k < d → ℕ}
    {A : (k : ℕ) → (hk0 : 0 < k) → (hkd : k < d) →
      Matrix (Fin (m k hk0 hkd)) (Fin (r ⟨k, Nat.lt_succ_of_le hkd.le⟩)) R}
    {B1 : Fin (n ⟨0, by omega⟩) → Fin (r ⟨1, by omega⟩) → R}
    {Bmid : (k : ℕ) → (hk0 : 0 < k) → (hk1 : k + 1 < d) →
      Fin (m k hk0 (by omega)) → Fin (n ⟨k, by omega⟩) → Fin (r ⟨k + 1, by omega⟩) → R}
    {Blast : Fin (m (d - 1) (by omega) (by omega)) → Fin (n ⟨d - 1, by omega⟩) → R}
    [Semiring R] (hAinj : ∀ k hk0 hkd, Function.Injective (A k hk0 hkd).mulVec)
    {H G : TTDecomposition d n r R}
    (hH : SatisfiesSketchedCDE hd r hr0 hrd m A B1 Bmid Blast H)
    (hG : SatisfiesSketchedCDE hd r hr0 hrd m A B1 Bmid Blast G) : H = G := by
  ext p γ x α
  by_cases hp0 : p.1 = 0
  · rcases p with ⟨pval, hpval⟩
    dsimp only at hp0; subst hp0
    have hγpos : 0 < r (⟨0, hpval⟩ : Fin d).castSucc := by
      have hc : (⟨0, hpval⟩ : Fin d).castSucc = 0 := Fin.ext rfl
      rw [hc, hr0]; exact Nat.zero_lt_one
    have hγ : γ = ⟨0, hγpos⟩ := Fin.ext (by
      have hc : (⟨0, hpval⟩ : Fin d).castSucc = 0 := Fin.ext rfl
      have h1 : r (⟨0, hpval⟩ : Fin d).castSucc = 1 := by rw [hc, hr0]
      have h2' : γ.1 < 1 := by rw [← h1]; exact γ.2
      change γ.1 = 0; omega)
    subst hγ; rw [hH.1 x α, hG.1 x α]
  · have hppos : 0 < p.1 := Nat.pos_of_ne_zero hp0
    by_cases hpl : p.1 + 1 < d
    · have heq : (A p.1 hppos p.2).mulVec (fun γ' ↦ H.cores p γ' x α) =
          (A p.1 hppos p.2).mulVec (fun γ' ↦ G.cores p γ' x α) := by
        rw [hH.2.1 p.1 hppos hpl x α, hG.2.1 p.1 hppos hpl x α]
      exact congr_fun (hAinj p.1 hppos p.2 heq) γ
    · rcases p with ⟨pval, hpval⟩
      dsimp only at hp0 hppos hpl
      have hpval_eq : pval = d - 1 := by omega
      subst hpval_eq
      have hαpos : 0 < r (⟨d - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ : Fin d).succ := by
        have hlast : (⟨d - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ : Fin d).succ =
            Fin.last d := Fin.ext (show d - 1 + 1 = d by omega)
        rw [hlast, hrd]; exact Nat.zero_lt_one
      have hα : α = ⟨0, hαpos⟩ := Fin.ext (by
        have hlast : (⟨d - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ : Fin d).succ = Fin.last d :=
          Fin.ext (show d - 1 + 1 = d by omega)
        have h3 : r (⟨d - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ : Fin d).succ = 1 := by
          rw [hlast, hrd]
        have h2' : α.1 < 1 := lt_of_lt_of_eq α.2 h3
        change α.1 = 0; omega)
      subst hα
      have heq : (A (d - 1) (by omega) (by omega)).mulVec
            (fun γ' ↦ H.cores ⟨d - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ γ' x ⟨0, hαpos⟩) =
          (A (d - 1) (by omega) (by omega)).mulVec
            (fun γ' ↦ G.cores ⟨d - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ γ' x ⟨0, hαpos⟩) := by
        have hH2 := hH.2.2 x
        have hG2 := hG.2.2 x
        simpa using hH2.trans hG2.symm
      exact congr_fun (hAinj (d - 1) (by omega) (by omega) heq) γ

/-- **Exact recovery of TT-RSS sketched CDEs and least-squares solutions**: let `f` have exact
column-space factors `Φ k`, let `I k` be injective nested prefix tables with sketched right-hand
blocks matching `leftSketchMat (I k) * Φ_{k+1}` and `leftSketchMat (I (d-1)) * f`, and let `A k`
be formed recursively via `systemMat`. Then `A k = leftSketchMat (I k) * Φ k`, exact CDE
solutions solve the sketched CDEs, and under full column rank of every `A k` the sketched CDEs
and Frobenius least-squares systems admit a unique solution `G` with `G.eval = f`. -/
theorem sketchedCDE_exact_recovery_of_full_rank {hd : 2 ≤ d} (f : ((q : Fin d) → Fin (n q)) → ℝ)
    (r : Fin (d + 1) → ℕ) (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1)
    (m : (k : ℕ) → 0 < k → k < d → ℕ)
    (I : (k : ℕ) → (hk0 : 0 < k) → (hkd : k < d) → Fin (m k hk0 hkd) → PrefixIdx d n k)
    (hI_inj : ∀ k hk0 hkd, Function.Injective (I k hk0 hkd))
    (hI_nested : ∀ (k : ℕ) (hk0 : 0 < k) (hk1 : k + 1 < d)
      (β : Fin (m (k + 1) (Nat.succ_pos k) hk1)),
      (prefixStepEquiv (n := n) k (by omega) (I (k + 1) (Nat.succ_pos k) hk1 β)).1 ∈
        Set.range (I k hk0 (by omega)))
    (Φ : (k : ℕ) → (hk0 : 0 < k) → (hkd : k < d) →
      Matrix (PrefixIdx d n k) (Fin (r ⟨k, Nat.lt_succ_of_le hkd.le⟩)) ℝ)
    (hrange : ∀ (k : ℕ) (hk0 : 0 < k) (hkd : k < d),
      LinearMap.range (Φ k hk0 hkd).mulVecLin =
        LinearMap.range (prefixUnfolding f k).mulVecLin)
    (B1 : Fin (n ⟨0, by omega⟩) → Fin (r ⟨1, by omega⟩) → ℝ)
    (hB1 : ∀ x α, B1 x α =
      Φ 1 Nat.zero_lt_one (by omega) ((prefixIdxOneEquiv (n := n) (by omega)).symm x) α)
    (Bmid : (k : ℕ) → (hk0 : 0 < k) → (hk1 : k + 1 < d) →
      Fin (m k hk0 (by omega)) → Fin (n ⟨k, by omega⟩) → Fin (r ⟨k + 1, by omega⟩) → ℝ)
    (hBmid : ∀ (k : ℕ) (hk0 : 0 < k) (hk1 : k + 1 < d) β x α,
      Bmid k hk0 hk1 β x α = ∑ u : PrefixIdx d n k,
        leftSketchMat (R := ℝ) (I k hk0 (by omega)) β u *
          Φ (k + 1) (Nat.succ_pos k) hk1 ((prefixStepEquiv (n := n) k (by omega)).symm (u, x)) α)
    (Blast : Fin (m (d - 1) (by omega) (by omega)) → Fin (n ⟨d - 1, by omega⟩) → ℝ)
    (hBlast : ∀ β x, Blast β x = ∑ u : PrefixIdx d n (d - 1),
      leftSketchMat (R := ℝ) (I (d - 1) (by omega) (by omega)) β u *
        prefixUnfolding f (d - 1) u ((suffixIdxLastEquiv (n := n) (by omega)).symm x))
    (A : (k : ℕ) → (hk0 : 0 < k) → (hkd : k < d) →
      Matrix (Fin (m k hk0 hkd)) (Fin (r ⟨k, Nat.lt_succ_of_le hkd.le⟩)) ℝ)
    (hA1 : A 1 Nat.zero_lt_one (by omega) =
      Matrix.of fun β₁ α ↦
        B1 ((prefixIdxOneEquiv (n := n) (by omega)) (I 1 Nat.zero_lt_one (by omega) β₁)) α)
    (hAmid : ∀ (k : ℕ) (hk0 : 0 < k) (hk1 : k + 1 < d),
      A (k + 1) (Nat.succ_pos k) hk1 =
        systemMat (stepSketch (R := ℝ) (by omega) (I k hk0 (by omega))
          (I (k + 1) (Nat.succ_pos k) hk1)) (Bmid k hk0 hk1)) :
    (∀ (k : ℕ) (hk0 : 0 < k) (hkd : k < d),
      A k hk0 hkd = leftSketchMat (R := ℝ) (I k hk0 hkd) * Φ k hk0 hkd) ∧
    (∀ G : TTDecomposition d n r ℝ,
      SatisfiesCDE hd f r hr0 hrd Φ G → SatisfiesSketchedCDE hd r hr0 hrd m A B1 Bmid Blast G) ∧
    ((∀ (k : ℕ) (hk0 : 0 < k) (hkd : k < d), Function.Injective (A k hk0 hkd).mulVec) →
      ∃! G : TTDecomposition d n r ℝ,
        SatisfiesSketchedCDE hd r hr0 hrd m A B1 Bmid Blast G ∧
          SatisfiesCDE hd f r hr0 hrd Φ G ∧
          (have : NeZero (r 0) := ⟨by rw [hr0]; exact Nat.one_ne_zero⟩
           have : NeZero (r (Fin.last d)) := ⟨by rw [hrd]; exact Nat.one_ne_zero⟩
           G.eval = f) ∧
          (∀ (k : ℕ) (hk0 : 0 < k) (hk1 : k + 1 < d),
            let Bmat : Matrix (Fin (m k hk0 (by omega)))
                (Fin (n ⟨k, by omega⟩) × Fin (r ⟨k + 1, by omega⟩)) ℝ :=
              Matrix.of fun β ⟨x, α⟩ ↦ Bmid k hk0 hk1 β x α
            let Gmat : Matrix (Fin (r ⟨k, by omega⟩))
                (Fin (n ⟨k, by omega⟩) × Fin (r ⟨k + 1, by omega⟩)) ℝ :=
              Matrix.of fun γ ⟨x, α⟩ ↦ G.cores ⟨k, by omega⟩ γ x α
            let Ak := A k hk0 (by omega)
            IsLeastSquaresMatSol Ak Bmat Gmat ∧ Gmat = (Akᵀ * Ak)⁻¹ * Akᵀ * Bmat) ∧
          (let BlastMat : Matrix (Fin (m (d - 1) (by omega) (by omega)))
              (Fin (n ⟨d - 1, by omega⟩)) ℝ :=
            Matrix.of fun β x ↦ Blast β x
           let GlastMat : Matrix (Fin (r ⟨d - 1, by omega⟩)) (Fin (n ⟨d - 1, by omega⟩)) ℝ :=
            Matrix.of fun γ x ↦
              G.cores ⟨d - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ γ x
                ⟨0, by
                  have hlast : (⟨d - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ : Fin d).succ =
                      Fin.last d := Fin.ext (show d - 1 + 1 = d by omega)
                  rw [hlast, hrd]; exact Nat.zero_lt_one⟩
           let Alast := A (d - 1) (by omega) (by omega)
           IsLeastSquaresMatSol Alast BlastMat GlastMat ∧
             GlastMat = (Alastᵀ * Alast)⁻¹ * Alastᵀ * BlastMat)) := by
  have hA_eq : ∀ (k : ℕ) (hk0 : 0 < k) (hkd : k < d),
      A k hk0 hkd = leftSketchMat (R := ℝ) (I k hk0 hkd) * Φ k hk0 hkd := by
    intro k hk0 hkd
    induction k with
    | zero => exact absurd hk0 (Nat.lt_irrefl 0)
    | succ k _ =>
      by_cases hkzero : k = 0
      · subst hkzero
        rw [hA1]
        ext β₁ α
        classical
        simp only [Matrix.of_apply, Matrix.mul_apply, leftSketchMat_apply, hB1]
        have hterm : ∀ u : PrefixIdx d n 1,
            ((have := Classical.decEq (PrefixIdx d n 1)
              if I 1 Nat.zero_lt_one hkd β₁ = u then (1 : ℝ) else 0) *
                Φ 1 Nat.zero_lt_one hkd u α) =
              if u = I 1 Nat.zero_lt_one hkd β₁ then
                Φ 1 Nat.zero_lt_one hkd ((prefixIdxOneEquiv (n := n) (by omega)).symm
                  (prefixIdxOneEquiv (n := n) (by omega) (I 1 Nat.zero_lt_one hkd β₁))) α
              else 0 := fun u ↦ by
          by_cases hu : u = I 1 Nat.zero_lt_one hkd β₁
          · subst hu; simp only [↓reduceIte, one_mul, Equiv.symm_apply_apply]
          · have hne : I 1 Nat.zero_lt_one hkd β₁ ≠ u := fun h ↦ hu h.symm
            simp [hu, hne]
        simp_rw [hterm]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Equiv.symm_apply_apply]
      · have hkpos : 0 < k := Nat.pos_of_ne_zero hkzero
        rw [hAmid k hkpos hkd]
        exact systemMat_eq_leftSketchMat_mul (by omega) (hI_inj k hkpos (by omega))
          (hI_nested k hkpos hkd) (Φ (k + 1) (Nat.succ_pos k) hkd) (Bmid k hkpos hkd)
          (hBmid k hkpos hkd)
  have hExact_to_sketched : ∀ G : TTDecomposition d n r ℝ,
      SatisfiesCDE hd f r hr0 hrd Φ G →
      SatisfiesSketchedCDE hd r hr0 hrd m A B1 Bmid Blast G := by
    intro G hG
    refine ⟨fun x α ↦ by rw [hG.1 x α, hB1 x α], fun k hk0 hk1 x α ↦ ?_, fun x ↦ ?_⟩
    · rw [hA_eq k hk0 (by omega), ← Matrix.mulVec_mulVec, hG.2.1 k hk0 hk1 x α]
      funext β; simp only [Matrix.mulVec, dotProduct, hBmid k hk0 hk1 β x α]
    · rw [hA_eq (d - 1) (by omega) (by omega), ← Matrix.mulVec_mulVec, hG.2.2 x]
      funext β; simp only [Matrix.mulVec, dotProduct, hBlast β x]
  refine ⟨hA_eq, hExact_to_sketched, fun hAinj ↦ ?_⟩
  have hΦinj : ∀ (k : ℕ) (hk0 : 0 < k) (hkd : k < d),
      Function.Injective (Φ k hk0 hkd).mulVec := fun k hk0 hkd v₁ v₂ hv ↦ by
    apply hAinj k hk0 hkd
    rw [hA_eq k hk0 hkd, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv]
  obtain ⟨G, hG, _⟩ := existsUnique_satisfiesCDE_of_mulVec_injective (hd := hd)
    f r hr0 hrd Φ hrange hΦinj
  have hGsk : SatisfiesSketchedCDE hd r hr0 hrd m A B1 Bmid Blast G := hExact_to_sketched G hG
  have hne0 : NeZero (r 0) := ⟨by rw [hr0]; exact Nat.one_ne_zero⟩
  have hned : NeZero (r (Fin.last d)) := ⟨by rw [hrd]; exact Nat.one_ne_zero⟩
  refine ⟨G, ⟨hGsk, hG, eval_eq_of_satisfiesCDE hG, fun k hk0 hk1 ↦ ?_, ?_⟩,
    fun H hH ↦ eq_of_satisfiesSketchedCDE hAinj hH.1 hGsk⟩
  · intro Bmat Gmat Ak
    have hmul : Ak * Gmat = Bmat := by
      ext β ⟨x, α⟩
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Bmat, Gmat, Ak] using
        congr_fun (hGsk.2.1 k hk0 hk1 x α) β
    have heq := eq_normal_inv_mul_of_mul_eq (hAinj k hk0 (by omega)) hmul
    exact ⟨heq.2, heq.1⟩
  · intro BlastMat GlastMat Alast
    have hmul : Alast * GlastMat = BlastMat := by
      ext β x
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, BlastMat, GlastMat, Alast] using
        congr_fun (hGsk.2.2 x) β
    have heq := eq_normal_inv_mul_of_mul_eq (hAinj (d - 1) (by omega) (by omega)) hmul
    exact ⟨heq.2, heq.1⟩

end SketchedCDEs

/-! ### 4. Continuous TT-RSS: embeddings, fitting, and trivial-embedding reduction -/

section ContinuousTTRSS

/-- Collocation matrix `embeddingMat Φ pts : Matrix (Fin d_k) (Fin m) R` evaluating embedding
basis functions `Φ i` at points `pts j`. -/
def embeddingMat {X : Type*} {dK m : ℕ} {R : Type*} (Φ : Fin dK → X → R) (pts : Fin m → X) :
    Matrix (Fin dK) (Fin m) R :=
  Matrix.of fun i j ↦ Φ i (pts j)

/-- Definitional expansion of `embeddingMat`. -/
theorem embeddingMat_def {X : Type*} {dK m : ℕ} {R : Type*}
    (Φ : Fin dK → X → R) (pts : Fin m → X) :
    embeddingMat Φ pts = Matrix.of fun i j ↦ Φ i (pts j) := by rfl

/-- Entrywise evaluation of `embeddingMat`. -/
@[simp, grind =] theorem embeddingMat_apply {X : Type*} {dK m : ℕ} {R : Type*}
    (Φ : Fin dK → X → R) (pts : Fin m → X) (i : Fin dK) (j : Fin m) :
    embeddingMat Φ pts i j = Φ i (pts j) := by rfl

/-- Trivial (discrete Kronecker delta) embedding `ϕ(i, j) = δ_{i, j}` reducing continuous TT-RSS to
the discrete case. -/
def trivialEmbedding {R : Type*} [Zero R] [One R] {m : ℕ} (i j : Fin m) : R :=
  if i = j then 1 else 0

/-- Definitional expansion of `trivialEmbedding`. -/
theorem trivialEmbedding_def {R : Type*} [Zero R] [One R] {m : ℕ} (i j : Fin m) :
    trivialEmbedding (R := R) i j = if i = j then 1 else 0 := by rfl

/-- Entrywise evaluation of `trivialEmbedding`. -/
@[simp, grind =] theorem trivialEmbedding_apply {R : Type*} [Zero R] [One R] {m : ℕ}
    (i j : Fin m) : trivialEmbedding (R := R) i j = if i = j then 1 else 0 := by rfl

/-- **Trivial-embedding reduction**: for `trivialEmbedding`, the embedding matrix on `id` is the
identity matrix `1`, and `fttEval (fun _ ↦ trivialEmbedding) G x` equals discrete `G.eval x`. -/
theorem trivialEmbedding_eq_discrete {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    {R : Type*} [CommSemiring R] [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (G : TTDecomposition d n r R) :
    (∀ p : Fin d, embeddingMat (trivialEmbedding (R := R) (m := n p)) id = 1) ∧
      (∀ x : (p : Fin d) → Fin (n p), fttEval (fun _ ↦ trivialEmbedding) G x = G.eval x) := by
  refine ⟨fun p ↦ ?_, fun x ↦ ?_⟩
  · ext i j
    simp [embeddingMat_apply, trivialEmbedding_apply, Matrix.one_apply]
  · simpa using fttEval_pts_of_lagrange (pts := fun p ↦ (id : Fin (n p) → Fin (n p)))
      (fun _ ↦ trivialEmbedding) G (fun _ j s ↦ by simp [trivialEmbedding_apply, eq_comm]) x

/-- **Fitting exactness theorem**: if a collocation matrix `tildePhi = widecheckPhi * E` holds for
`E = embeddingMat Φ pts` whose transpose `Eᵀ` has injective `mulVec` over `ℝ` (equivalently, `E`
has full row rank, requiring `m ≥ d_k`), then `widecheckPhi` is uniquely recovered by the Frobenius
least-squares solution `tildePhi * Eᵀ * (E * Eᵀ)⁻¹`. -/
theorem fitting_exact_of_full_row_rank {X : Type*}
    {dK m rows : ℕ} (Φ : Fin dK → X → ℝ) (pts : Fin m → X)
    (widecheckPhi : Matrix (Fin rows) (Fin dK) ℝ)
    (tildePhi : Matrix (Fin rows) (Fin m) ℝ)
    (hfit : tildePhi = widecheckPhi * embeddingMat Φ pts)
    (hinj : Function.Injective (embeddingMat Φ pts)ᵀ.mulVec) :
    dK ≤ m ∧
      (∀ M : Matrix (Fin dK) (Fin rows) ℝ,
        IsLeastSquaresMatSol (embeddingMat Φ pts)ᵀ tildePhiᵀ M ↔ M = widecheckPhiᵀ) ∧
      widecheckPhi = tildePhi * (embeddingMat Φ pts)ᵀ *
        (embeddingMat Φ pts * (embeddingMat Φ pts)ᵀ)⁻¹ := by
  let E := embeddingMat Φ pts
  have hrank : Eᵀ.rank = Fintype.card (Fin dK) :=
    (Matrix.rank_eq_card_iff_mulVec_injective Eᵀ).mpr hinj
  have hdle : dK ≤ m := by
    have hle : Eᵀ.rank ≤ Fintype.card (Fin m) := Matrix.rank_le_card_height Eᵀ
    simpa [hrank, Fintype.card_fin] using hle
  have hmul : Eᵀ * widecheckPhiᵀ = tildePhiᵀ := by rw [hfit, Matrix.transpose_mul]
  have hw_eq := (eq_normal_inv_mul_of_mul_eq hinj hmul).1
  have hls_iff : ∀ M : Matrix (Fin dK) (Fin rows) ℝ,
      IsLeastSquaresMatSol Eᵀ tildePhiᵀ M ↔ M = widecheckPhiᵀ := fun M ↦ by
    rw [isLeastSquaresMatSol_iff_eq_normal_inv_mul hinj, ← hw_eq]
  have hw2 : widecheckPhi = tildePhi * Eᵀ * (E * Eᵀ)⁻¹ := by
    have hwT := congrArg Matrix.transpose hw_eq
    simp only [Matrix.transpose_transpose, Matrix.transpose_mul, Matrix.mul_assoc] at hwT
    have hsym : (E * Eᵀ)ᵀ = E * Eᵀ := by simp [Matrix.transpose_mul]
    rw [Matrix.transpose_nonsing_inv, hsym] at hwT
    simpa [Matrix.mul_assoc] using hwT
  exact ⟨hdle, hls_iff, hw2⟩

/-- **Orthonormal basis fitting**: if the embedding functions `Φ : Fin dK → X → ℝ` are orthonormal
with respect to a measure `μ` on a set `s : Set X`, then integrating a linear combination
`∑ i, c i * Φ i x` against `Φ j` over `s` recovers the coefficient `c j` exactly. -/
theorem orthonormal_fitting_exact {X : Type*} [MeasurableSpace X] {dK : ℕ}
    {μ : MeasureTheory.Measure X} {s : Set X} (Φ : Fin dK → X → ℝ)
    (hint : ∀ i j, MeasureTheory.IntegrableOn (fun x ↦ Φ i x * Φ j x) s μ)
    (horth : ∀ i j, ∫ x in s, Φ i x * Φ j x ∂μ = if i = j then 1 else 0)
    (c : Fin dK → ℝ) (j : Fin dK) :
    ∫ x in s, (∑ i, c i * Φ i x) * Φ j x ∂μ = c j := by
  have hsum : (fun x ↦ (∑ i, c i * Φ i x) * Φ j x) =
      fun x ↦ ∑ i, c i * (Φ i x * Φ j x) := by
    ext x
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hint' : ∀ i ∈ Finset.univ,
      MeasureTheory.Integrable (fun x ↦ c i * (Φ i x * Φ j x)) (μ.restrict s) :=
    fun i _ ↦ (hint i j).integrable.const_mul (c i)
  rw [hsum, MeasureTheory.integral_finsetSum Finset.univ hint']
  simp_rw [MeasureTheory.integral_const_mul, horth]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Continuous embedded recursive step tensor `\check{s}_k(β_k, β_{k-1}, i_k)` evaluating
`Φ_k i_k (x_k^{β_k})` when `I_{k-1} β_{k-1}` matches the `(k-1)`-prefix of `I_k β_k`, and `0`
otherwise. -/
noncomputable def contStepSketch {d : ℕ} {X : Fin d → Type*} {R : Type*} [Zero R]
    {dK mL mR k : ℕ} (hk : k < d)
    (Iprev : Fin mL → (q : {q : Fin d // q.1 < k}) → X q.1)
    (Icurr : Fin mR → (q : {q : Fin d // q.1 < k + 1}) → X q.1)
    (Φk : Fin dK → X ⟨k, hk⟩ → R) (βcurr : Fin mR) (βprev : Fin mL) (i : Fin dK) : R :=
  have := Classical.decEq ((q : {q : Fin d // q.1 < k}) → X q.1)
  if (fun q : {q : Fin d // q.1 < k} ↦ Icurr βcurr ⟨q.1, Nat.lt_succ_of_lt q.2⟩) =
      Iprev βprev
    then Φk i (Icurr βcurr ⟨⟨k, hk⟩, Nat.lt_succ_self k⟩)
    else 0

/-- Definitional expansion of `contStepSketch`. -/
theorem contStepSketch_def {d : ℕ} {X : Fin d → Type*} {R : Type*} [Zero R]
    {dK mL mR k : ℕ} (hk : k < d)
    (Iprev : Fin mL → (q : {q : Fin d // q.1 < k}) → X q.1)
    (Icurr : Fin mR → (q : {q : Fin d // q.1 < k + 1}) → X q.1)
    (Φk : Fin dK → X ⟨k, hk⟩ → R) (βcurr : Fin mR) (βprev : Fin mL) (i : Fin dK) :
    contStepSketch hk Iprev Icurr Φk βcurr βprev i =
      have := Classical.decEq ((q : {q : Fin d // q.1 < k}) → X q.1)
      if (fun q : {q : Fin d // q.1 < k} ↦ Icurr βcurr ⟨q.1, Nat.lt_succ_of_lt q.2⟩) =
          Iprev βprev
        then Φk i (Icurr βcurr ⟨⟨k, hk⟩, Nat.lt_succ_self k⟩)
        else 0 := by rfl

/-- Continuous SystemForming matrix `\widecheck{A}_k` obtained by contracting `contStepSketch` with
the trimmed coefficient tensor `\widecheck{B}_k`. -/
def contSystemMat {R : Type*} [Semiring R] {dK mL mR rK : ℕ}
    (scheck : Fin mR → Fin mL → Fin dK → R) (Bcheck : Fin mL → Fin dK → Fin rK → R) :
    Matrix (Fin mR) (Fin rK) R :=
  systemMat scheck Bcheck

/-- Definitional expansion of `contSystemMat`. -/
theorem contSystemMat_def {R : Type*} [Semiring R] {dK mL mR rK : ℕ}
    (scheck : Fin mR → Fin mL → Fin dK → R) (Bcheck : Fin mL → Fin dK → Fin rK → R) :
    contSystemMat scheck Bcheck = systemMat scheck Bcheck := by rfl

/-- **Continuous SystemForming evaluation identity**: when `Iprev` is injective and `Icurr` is
nested in `Iprev` (the prefix of `Icurr βcurr` equals `Iprev β₀`), `contSystemMat` evaluates the
basis expansion `∑ i, Bcheck β₀ i α * Φk i (x_k^{βcurr})` at the pivot coordinates. -/
theorem contSystemMat_eq_eval_at_pivots {d : ℕ} {X : Fin d → Type*} {R : Type*} [CommSemiring R]
    {dK mL mR rK k : ℕ} (hk : k < d)
    {Iprev : Fin mL → (q : {q : Fin d // q.1 < k}) → X q.1}
    {Icurr : Fin mR → (q : {q : Fin d // q.1 < k + 1}) → X q.1}
    (hIprev : Function.Injective Iprev)
    (Φk : Fin dK → X ⟨k, hk⟩ → R)
    (Bcheck : Fin mL → Fin dK → Fin rK → R)
    (βcurr : Fin mR) (β₀ : Fin mL)
    (hβ₀ : (fun q : {q : Fin d // q.1 < k} ↦ Icurr βcurr ⟨q.1, Nat.lt_succ_of_lt q.2⟩) =
      Iprev β₀)
    (α : Fin rK) :
    contSystemMat (contStepSketch hk Iprev Icurr Φk) Bcheck βcurr α =
      ∑ i : Fin dK, Bcheck β₀ i α * Φk i (Icurr βcurr ⟨⟨k, hk⟩, Nat.lt_succ_self k⟩) := by
  classical
  simp only [contSystemMat_def, systemMat_apply, contStepSketch_def]
  have hterm : ∀ βprev : Fin mL,
      (∑ i : Fin dK,
        (have := Classical.decEq ((q : {q : Fin d // q.1 < k}) → X q.1)
          if (fun q : {q : Fin d // q.1 < k} ↦ Icurr βcurr ⟨q.1, Nat.lt_succ_of_lt q.2⟩) =
              Iprev βprev
            then Φk i (Icurr βcurr ⟨⟨k, hk⟩, Nat.lt_succ_self k⟩)
            else 0) * Bcheck βprev i α) =
        if βprev = β₀ then
          ∑ i : Fin dK, Bcheck β₀ i α * Φk i (Icurr βcurr ⟨⟨k, hk⟩, Nat.lt_succ_self k⟩)
        else 0 := by
    intro βprev
    by_cases hβ : βprev = β₀
    · subst hβ
      simp only [↓reduceIte, hβ₀]
      refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    · have hne : (fun q : {q : Fin d // q.1 < k} ↦ Icurr βcurr ⟨q.1, Nat.lt_succ_of_lt q.2⟩) ≠
          Iprev βprev := by
        intro h; rw [hβ₀] at h; exact hβ (hIprev h).symm
      simp [hβ, hne]
  simp_rw [hterm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

end ContinuousTTRSS

end Papers.arxiv_2501_06300
