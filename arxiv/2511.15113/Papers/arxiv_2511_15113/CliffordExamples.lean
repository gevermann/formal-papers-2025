module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrés Rubiano, "Smooth geometry of graded
   skew Clifford algebras", arXiv:2511.15113 (v1), https://arxiv.org/abs/2511.15113. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_15113.SmoothnessCriteria

import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Graded.ExtendByZero

/-!
# Section 4 Clifford Examples: Printed Relations, Matrix Rank Collapse, and Obstructions

This module analyzes under standard Lean axioms all four examples of graded skew Clifford
algebras from Section 4 (`\label{examples}` and `\label{ExampleNoDS}`):
1. First four-generator family (`Example41PrintedRels`, `example41PrintedQuotient`,
   `example41_collapse_of_printed_and_matrix`, `example41_collapse_nonvacuous_complex`,
   `example41_not_congruenceDiag`, `example41_exteriorDiff_obstruction`): proves generator linear
   independence in the presented algebra, shows that combining the printed defining relations with
   the matrix equations forces `x_r^2 = 0` and `y_l = 0` (with a non-vacuous `ℂ`-witness on
   `TrivSqZeroExt ℂ (Fin 4 → ℂ)`), proves non-congruence-diagonalizability, and establishes the
   twisted exterior differential obstruction.
2. Second four-generator family (`Example42PrintedRels`,
   `example42_y_dependent_and_finrank_le_two`, `example42_dependent_nonvacuous_rat`,
   `example42_not_congruenceDiag`, `example42_exteriorDiff_obstruction`): shows `y_3 = y_1` and
   `y_0 = α₁ y_2 + β₁ y_1` (leaving at most `2`-dimensional `y`- and `Y`-spans, with a non-vacuous
   `ℚ`-witness), proves via a rank-one congruence-invariant null-vector argument that `example42M`
   is never simultaneously diagonalizable by congruence even when `α₂ = β₂ = 0`, and establishes
   the twisted exterior differential obstruction.
3. Third four-generator family (`Example43PrintedRels`, `example43_finrank_Y_le_three`,
   `example43_sq_zero_of_isGradedSkewCliffordAlgebra`, `example43_collapse_of_printed_and_matrix`,
   `example43_collapse_nonvacuous_rat`, `example43_not_congruenceDiag`,
   `example43_exteriorDiff_obstruction`): bounds the `Y`-span rank by `3`, deduces `x_0^2 = 0`,
   `x_2^2 = 0`, `y_0 = 0`, `y_1 = y_3`, and `Y`-span rank `≤ 1`, proves
   non-congruence-diagonalizability, and establishes the exterior differential obstruction.
4. Three-generator Nafari–Vancliff family (`Example44PrintedRels`,
   `example44_printedRels_of_skewClifford`, `example44_nonvacuous_rat`,
   `example44_not_congruenceDiag`, `example44_exteriorDiff_obstruction`): proves that
   `IsGradedSkewCliffordAlgebra` automatically entails the printed relations in characteristic not
   `2`, rules out simultaneous congruence diagonalization, and establishes the exterior
   differential obstruction.

## Main declarations

* `Example41PrintedRels`, `example41PrintedRelSet`, `example41PrintedQuotient`,
  `example41PrintedGen`, `example41PrintedRels_gen`, `linearIndependent_example41PrintedGen`,
  `example41_collapse_of_printed_and_matrix`, `example41_collapse_nonvacuous_complex`,
  `example41_not_congruenceDiag`, `example41_exteriorDiff_obstruction`.
* `Example42PrintedRels`, `example42_y_dependent_and_finrank_le_two`,
  `example42_dependent_nonvacuous_rat`, `example42_not_congruenceDiag`,
  `example42_exteriorDiff_obstruction`.
* `Example43PrintedRels`, `example43_finrank_Y_le_three`,
  `example43_sq_zero_of_isGradedSkewCliffordAlgebra`, `example43_collapse_of_printed_and_matrix`,
  `example43_collapse_nonvacuous_rat`, `example43_not_congruenceDiag`,
  `example43_exteriorDiff_obstruction`.
* `Example44PrintedRels`, `example44_printedRels_of_skewClifford`, `example44_nonvacuous_rat`,
  `example44_not_congruenceDiag`, `example44_exteriorDiff_obstruction`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2511.15113v1`), Section 4
(`\label{examples}`, lines 723–947):
* Lines 727–781 (First example): `Example41PrintedRels`, `example41PrintedQuotient`,
  `linearIndependent_example41PrintedGen`, `example41_collapse_of_printed_and_matrix`,
  `example41_collapse_nonvacuous_complex`, `example41_not_congruenceDiag`,
  `example41_exteriorDiff_obstruction`.
* Lines 784–844 (Second example): `Example42PrintedRels`,
  `example42_y_dependent_and_finrank_le_two`, `example42_dependent_nonvacuous_rat`,
  `example42_not_congruenceDiag`, `example42_exteriorDiff_obstruction`.
* Lines 847–907 (Third example): `Example43PrintedRels`, `example43_finrank_Y_le_three`,
  `example43_sq_zero_of_isGradedSkewCliffordAlgebra`, `example43_collapse_of_printed_and_matrix`,
  `example43_collapse_nonvacuous_rat`, `example43_not_congruenceDiag`,
  `example43_exteriorDiff_obstruction`.
* Lines 910–947 (`\label{ExampleNoDS}`, Fourth example): `Example44PrintedRels`,
  `example44_printedRels_of_skewClifford`, `example44_nonvacuous_rat`,
  `example44_not_congruenceDiag`, `example44_exteriorDiff_obstruction`.

## Formalization Notes

* In the first three four-generator examples (`main.tex`, lines 727–907), the displayed matrix
  systems `example41M`, `example42M`, and `example43M` together with the printed generator
  relations force linear dependence of `y_1, …, y_4` and rank collapse of the `Y`-span
  (`finrank = 0`, `≤ 2`, and `≤ 1` respectively). Furthermore, all four matrix families fail both
  simultaneous congruence diagonalizability and the twisted exterior differential compatibility
  criterion (`exteriorDiff_sum_sq_eq_zero_iff_isDiag`).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2511_15113

attribute [local instance] DifferentialCalculus.instRing DifferentialCalculus.instAlgebra
/-! ### Shared Infrastructure -/

section SharedHelpers

private noncomputable def tszeVecBasis (k : Type*) [Field k] (n : ℕ) :
    Module.Basis (Fin (n + 1)) k (TrivSqZeroExt k (Fin n → k)) :=
  (Pi.basisFun k (Fin (n + 1))).map
    { toFun := fun f ↦
        TrivSqZeroExt.inl (f 0) + TrivSqZeroExt.inr (fun i : Fin n ↦ f i.succ)
      invFun := fun z j ↦ Fin.cases z.fst (fun i ↦ z.snd i) j
      left_inv := fun f ↦ by
        ext j
        cases j using Fin.cases with
        | zero => simp
        | succ i => simp
      right_inv := fun z ↦ by
        ext <;> simp
      map_add' := fun f g ↦ by
        ext <;> simp
      map_smul' := fun r f ↦ by
        ext <;> simp }

private lemma tszeVecBasis_zero {k : Type*} [Field k] (n : ℕ) :
    tszeVecBasis k n 0 = 1 := by
  ext <;> simp [tszeVecBasis]

private lemma tszeVecBasis_succ {k : Type*} [Field k] {n : ℕ} (i : Fin n) :
    tszeVecBasis k n i.succ = TrivSqZeroExt.inr (Pi.single i (1 : k)) := by
  ext
  · simp [tszeVecBasis]
  · simp [tszeVecBasis, Pi.single_apply, Fin.succ_inj, eq_comm]

private noncomputable def tszeVecNatPiece (k : Type*) [Field k] (n d : ℕ) :
    Submodule k (TrivSqZeroExt k (Fin n → k)) :=
  Submodule.span k (tszeVecBasis k n '' { j : Fin (n + 1) | (if j = 0 then 0 else 1) = d })

private noncomputable instance instGradedAlgebraTszeVecNat (k : Type*) [Field k] (n : ℕ) :
    GradedAlgebra (tszeVecNatPiece k n) :=
  let instGM : SetLike.GradedMonoid (tszeVecNatPiece k n) :=
    { one_mem := by
        rw [← tszeVecBasis_zero]
        exact Submodule.subset_span ⟨0, by simp, rfl⟩
      mul_mem := fun i j a b ha hb ↦ by
        have hmul : a * b ∈ tszeVecNatPiece k n i * tszeVecNatPiece k n j :=
          Submodule.mul_mem_mul ha hb
        refine (?_ : tszeVecNatPiece k n i * tszeVecNatPiece k n j ≤
          tszeVecNatPiece k n (i + j)) hmul
        rw [tszeVecNatPiece, tszeVecNatPiece, Submodule.span_mul_span, Submodule.span_le]
        rintro _ ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
        change tszeVecBasis k n u * tszeVecBasis k n v ∈ tszeVecNatPiece k n (i + j)
        cases u using Fin.cases with
        | zero =>
          rw [tszeVecBasis_zero, one_mul]
          have hi0 : i = 0 := by simpa using hu.symm
          subst hi0; rw [zero_add]
          exact Submodule.subset_span ⟨v, hv, rfl⟩
        | succ u' =>
          cases v using Fin.cases with
          | zero =>
            rw [tszeVecBasis_zero, mul_one]
            have hj0 : j = 0 := by simpa using hv.symm
            subst hj0; rw [add_zero]
            exact Submodule.subset_span ⟨u'.succ, hu, rfl⟩
          | succ v' =>
            rw [tszeVecBasis_succ, tszeVecBasis_succ, TrivSqZeroExt.inr_mul_inr]
            exact zero_mem _ }
  let hint : DirectSum.IsInternal (tszeVecNatPiece k n) :=
    (tszeVecBasis k n).isInternal_span_image_fiber (fun j : Fin (n + 1) ↦ if j = 0 then 0 else 1)
  hint.gradedAlgebra

private noncomputable def tszeVecGrading (k : Type*) [Field k] (n : ℕ) :
    ℤ → Submodule k (TrivSqZeroExt k (Fin n → k)) :=
  TauCeti.Graded.extendByZero (tszeVecNatPiece k n)

private noncomputable instance instGradedAlgebraTszeVec (k : Type*) [Field k] (n : ℕ) :
    GradedAlgebra (tszeVecGrading k n) :=
  TauCeti.Graded.gradedAlgebraExtendByZero (tszeVecNatPiece k n)

private lemma tszeVec_inr_mem_grade_one {k : Type*} [Field k] {n : ℕ} (i : Fin n) :
    (TrivSqZeroExt.inr (Pi.single i (1 : k)) : TrivSqZeroExt k (Fin n → k)) ∈
      tszeVecGrading k n 1 := by
  change _ ∈ TauCeti.Graded.extendByZero (tszeVecNatPiece k n) (1 : ℕ)
  rw [TauCeti.Graded.extendByZero_natCast, ← tszeVecBasis_succ i]
  exact Submodule.subset_span ⟨i.succ, by simp [Fin.succ_ne_zero], rfl⟩

private lemma fst_sum_inr {k M : Type*} [Semiring k] [AddCommMonoid M] [Module k M]
    {ι : Type*} (s : Finset ι) (f : ι → k) (v : ι → M) :
    (∑ i ∈ s, f i • (TrivSqZeroExt.inr (v i) : TrivSqZeroExt k M)).fst = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma snd_sum_inr {k M : Type*} [Semiring k] [AddCommMonoid M] [Module k M]
    {ι : Type*} (s : Finset ι) (f : ι → k) (v : ι → M) :
    (∑ i ∈ s, f i • (TrivSqZeroExt.inr (v i) : TrivSqZeroExt k M)).snd = ∑ i ∈ s, f i • v i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma tszeVec_adjoin_eq_top {k : Type*} [Field k] (n : ℕ)
    (y : Fin n → TrivSqZeroExt k (Fin n → k)) :
    Algebra.adjoin k
      (Set.range (fun i : Fin n ↦ (TrivSqZeroExt.inr (Pi.single i (1 : k)) :
          TrivSqZeroExt k (Fin n → k))) ∪ Set.range y) = ⊤ := by
  rw [eq_top_iff]
  rintro z -
  have hz : z = algebraMap k (TrivSqZeroExt k (Fin n → k)) z.fst +
      ∑ i : Fin n, z.snd i • TrivSqZeroExt.inr (Pi.single i (1 : k)) := by
    ext
    · simp [Algebra.algebraMap_eq_smul_one, fst_sum_inr]
    · simp [Algebra.algebraMap_eq_smul_one, snd_sum_inr, Finset.sum_apply, Pi.single_apply]
  rw [hz]
  refine Subalgebra.add_mem _ (Subalgebra.algebraMap_mem _ z.fst)
    (Subalgebra.sum_mem _ fun i _ ↦
      Subalgebra.smul_mem _ (Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)) (z.snd i))

private lemma tszeVec_linearIndependent {k : Type*} [Field k] (n : ℕ) :
    LinearIndependent k (fun i : Fin n ↦
      (TrivSqZeroExt.inr (Pi.single i (1 : k)) : TrivSqZeroExt k (Fin n → k))) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hi := congrFun (congrArg TrivSqZeroExt.snd hc) i
  simp only [TrivSqZeroExt.snd_sum, TrivSqZeroExt.snd_smul, TrivSqZeroExt.snd_inr,
    TrivSqZeroExt.snd_zero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
  rwa [Finset.sum_eq_single i (fun _ _ hji ↦ by simp [Pi.single_eq_of_ne hji.symm])
    (absurd (Finset.mem_univ i)), Pi.single_eq_same, mul_one] at hi

private lemma exists_grading_tsze_skewClifford {k : Type*} [Field k] {n : ℕ}
    {μ : Matrix (Fin n) (Fin n) k} {M : Fin n → Matrix (Fin n) (Fin n) k}
    (hμ : IsSkewParamMatrix μ) (hM : ∀ l : Fin n, IsMuSymmetric μ (M l)) :
    ∃ (𝒜 : ℤ → Submodule k (TrivSqZeroExt k (Fin n → k))) (_ : GradedAlgebra 𝒜),
      IsGradedSkewCliffordAlgebra k μ M 𝒜
        (fun r : Fin n ↦ TrivSqZeroExt.inr (Pi.single r (1 : k))) (fun _ ↦ 0) :=
  ⟨tszeVecGrading k n, instGradedAlgebraTszeVec k n,
    { isSkewParam := hμ
      isMuSymm := hM
      x_mem := tszeVec_inr_mem_grade_one
      y_mem := fun _ ↦ zero_mem _
      adjoin_eq_top := tszeVec_adjoin_eq_top n _
      skew_rel := fun a b ↦ by simp [TrivSqZeroExt.inr_mul_inr]
      exists_normalizing := ⟨fun _ ↦ 0, isNormalizingSequence_of_mem_center (k := k) fun _ ↦
        Subalgebra.zero_mem _, rfl⟩ }⟩

private lemma finrank_span_Y_le_of_span_y {k C : Type*} [Field k] [AddCommGroup C] [Module k C]
    {n : ℕ} (M : Fin n → Matrix (Fin n) (Fin n) k) (y : Fin n → C) :
    Module.finrank k
        (Submodule.span k {c : C | ∃ i j : Fin n, c = skewCliffordYMatrix M y i j}) ≤
      Module.finrank k (Submodule.span k (Set.range y)) := by
  have : Module.Finite k (Submodule.span k (Set.range y)) :=
    FiniteDimensional.span_of_finite k (Set.toFinite (Set.range y))
  have hle : Submodule.span k {c : C | ∃ i j : Fin n, c = skewCliffordYMatrix M y i j} ≤
      Submodule.span k (Set.range y) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, j, rfl⟩
    rw [skewCliffordYMatrix_apply]
    exact Submodule.sum_mem _ fun l _ ↦
      Submodule.smul_mem _ (M l i j) (Submodule.subset_span (Set.mem_range_self l))
  exact Submodule.finrank_mono hle

private lemma congruentMatrices_eq {k : Type*} [CommRing k] {n : ℕ}
    (P : Matrix.GeneralLinearGroup (Fin n) k) (M : Fin n → Matrix (Fin n) (Fin n) k)
    (l : Fin n) : congruentMatrices P M l = P.1ᵀ * M l * P.1 := by
  ext u v
  rw [congruentMatrices_apply, Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  exact Finset.sum_comm

private lemma not_congruenceDiag_of_not_isSymm {k : Type*} [Field k] {n : ℕ}
    {M : Fin n → Matrix (Fin n) (Fin n) k} {l i j : Fin n} (hneq : M l i j ≠ M l j i) :
    ¬ ∃ P : Matrix.GeneralLinearGroup (Fin n) k,
      ∀ m : Fin n, (congruentMatrices P M m).IsDiag := by
  rintro ⟨P, hDiag⟩
  have hD_symm : (congruentMatrices P M l).IsSymm := (hDiag l).isSymm
  have hQ_eq : P.1 * (P⁻¹).1 = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hQT_eq : (P⁻¹).1ᵀ * P.1ᵀ = 1 := by
    rw [← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.transpose_one]
  have hM_eq : M l = (P⁻¹).1ᵀ * congruentMatrices P M l * (P⁻¹).1 := by
    rw [congruentMatrices_eq]
    calc
      M l = ((P⁻¹).1ᵀ * P.1ᵀ) * M l * (P.1 * (P⁻¹).1) := by
            rw [hQT_eq, hQ_eq, Matrix.one_mul, Matrix.mul_one]
      _ = (P⁻¹).1ᵀ * (P.1ᵀ * M l * P.1) * (P⁻¹).1 := by simp only [Matrix.mul_assoc]
  have hM_symm : (M l).IsSymm := by
    rw [hM_eq, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hD_symm.eq, Matrix.mul_assoc]
  exact hneq (hM_symm.apply j i)

private lemma exists_rankOne_null_vec {k : Type*} [Field k] [NeZero (2 : k)] {n : ℕ}
    {M : Fin n → Matrix (Fin n) (Fin n) k} {l₀ r₀ : Fin n}
    (hRankOne : ∀ a b : Fin n, M l₀ a b = if a = r₀ ∧ b = r₀ then 2 else 0)
    (P : Matrix.GeneralLinearGroup (Fin n) k)
    (hDiag : ∀ l : Fin n, (congruentMatrices P M l).IsDiag) :
    ∃ v : Fin n → k, v r₀ ≠ 0 ∧ ∀ l u : Fin n, u ≠ r₀ → ∑ s : Fin n, M l u s * v s = 0 := by
  have h2 : (2 : k) ≠ 0 := NeZero.ne (2 : k)
  have hPQ : P.1 * (P⁻¹).1 = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hQT : (P⁻¹).1ᵀ * P.1ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hPQ, Matrix.transpose_one]
  have hD0 : ∀ a b : Fin n, a ≠ b → P.1 r₀ a * P.1 r₀ b = 0 := by
    intro a b hab
    have h0 : congruentMatrices P M l₀ a b = 0 := hDiag l₀ hab
    rw [congruentMatrices_eq, Matrix.mul_apply] at h0
    have hsum : ∑ x : Fin n, (P.1ᵀ * M l₀) a x * P.1 x b = 2 * (P.1 r₀ a * P.1 r₀ b) := by
      rw [Finset.sum_eq_single r₀ (fun x _ hxr ↦ ?_) (absurd (Finset.mem_univ r₀))]
      · rw [Matrix.mul_apply, Finset.sum_eq_single r₀ (fun y _ hyr ↦ ?_)
          (absurd (Finset.mem_univ r₀))]
        · simp only [Matrix.transpose_apply, hRankOne r₀ r₀, and_self, ↓reduceIte]
          ring1
        · simp only [hRankOne y r₀, hyr, false_and, ↓reduceIte, mul_zero]
      · rw [Matrix.mul_apply, Finset.sum_eq_zero fun y _ ↦ ?_, zero_mul]
        simp only [hRankOne y x, hxr, and_false, ↓reduceIte, mul_zero]
    rw [hsum] at h0
    exact (mul_eq_zero.mp h0).resolve_left h2
  have hex : ∃ a₀ : Fin n, P.1 r₀ a₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have h1 : (P.1 * (P⁻¹).1) r₀ r₀ = 1 := by rw [hPQ, Matrix.one_apply_eq]
    rw [Matrix.mul_apply] at h1
    have h0 : ∑ b : Fin n, P.1 r₀ b * (P⁻¹).1 b r₀ = 0 :=
      Finset.sum_eq_zero fun b _ ↦ by rw [hall b, zero_mul]
    exact zero_ne_one (h0.symm.trans h1)
  rcases hex with ⟨a₀, ha₀⟩
  have hrow : ∀ b : Fin n, b ≠ a₀ → P.1 r₀ b = 0 := fun b hba ↦
    (mul_eq_zero.mp (hD0 b a₀ hba)).resolve_right ha₀
  have hinv_col : ∀ u : Fin n, u ≠ r₀ → (P⁻¹).1 a₀ u = 0 := by
    intro u hur
    have h0 : (P.1 * (P⁻¹).1) r₀ u = 0 := by rw [hPQ, Matrix.one_apply_ne hur.symm]
    rw [Matrix.mul_apply, Finset.sum_eq_single a₀ (fun b _ hba ↦ by rw [hrow b hba, zero_mul])
      (absurd (Finset.mem_univ a₀))] at h0
    exact (mul_eq_zero.mp h0).resolve_left ha₀
  refine ⟨fun r ↦ P.1 r a₀, ha₀, fun l u hur ↦ ?_⟩
  have hmat : M l * P.1 = (P⁻¹).1ᵀ * congruentMatrices P M l := by
    rw [congruentMatrices_eq]
    calc
      M l * P.1 = ((P⁻¹).1ᵀ * P.1ᵀ) * M l * P.1 := by rw [hQT, Matrix.one_mul]
      _ = (P⁻¹).1ᵀ * (P.1ᵀ * M l * P.1) := by simp only [Matrix.mul_assoc]
  have hentry := congrArg (fun A : Matrix (Fin n) (Fin n) k ↦ A u a₀) hmat
  rw [Matrix.mul_apply, Matrix.mul_apply] at hentry
  have hrhs : ∑ b : Fin n, (P⁻¹).1ᵀ u b * congruentMatrices P M l b a₀ = 0 := by
    rw [Finset.sum_eq_single a₀ (fun b _ hba ↦ by rw [hDiag l hba, mul_zero])
      (absurd (Finset.mem_univ a₀)), Matrix.transpose_apply, hinv_col u hur, zero_mul]
  exact hentry.trans hrhs

end SharedHelpers

/-! ### 1. First Four-Generator Example (`\label{examples}`, First Example) -/

section Example41

/-- Printed defining relations on generators `x : Fin 4 → C` for the first four-generator
example. -/
@[expose] def Example41PrintedRels {k C : Type*} [Field k] [Ring C] [Algebra k C]
    (i_unit j_param γ : k) (x : Fin 4 → C) : Prop :=
  x 0 * x 3 + i_unit • (x 3 * x 0) = 0 ∧
    x 2 ^ 2 = x 0 ^ 2 ∧
    x 0 * x 2 - x 2 * x 0 = x 1 ^ 2 ∧
    x 1 * x 2 - j_param⁻¹ • (x 2 * x 1) = 0 ∧
    x 3 ^ 2 = x 1 ^ 2 ∧
    x 1 * x 3 - x 3 * x 1 = γ • x 0 ^ 2

/-- Definitional unfolding of `Example41PrintedRels`. -/
theorem example41PrintedRels_def {k C : Type*} [Field k] [Ring C] [Algebra k C]
    (i_unit j_param γ : k) (x : Fin 4 → C) :
    Example41PrintedRels i_unit j_param γ x =
      (x 0 * x 3 + i_unit • (x 3 * x 0) = 0 ∧
        x 2 ^ 2 = x 0 ^ 2 ∧
        x 0 * x 2 - x 2 * x 0 = x 1 ^ 2 ∧
        x 1 * x 2 - j_param⁻¹ • (x 2 * x 1) = 0 ∧
        x 3 ^ 2 = x 1 ^ 2 ∧
        x 1 * x 3 - x 3 * x 1 = γ • x 0 ^ 2) := rfl

@[simp, grind =]
theorem example41PrintedRels_iff {k C : Type*} [Field k] [Ring C] [Algebra k C]
    (i_unit j_param γ : k) (x : Fin 4 → C) :
    Example41PrintedRels i_unit j_param γ x ↔
      x 0 * x 3 + i_unit • (x 3 * x 0) = 0 ∧
        x 2 ^ 2 = x 0 ^ 2 ∧
        x 0 * x 2 - x 2 * x 0 = x 1 ^ 2 ∧
        x 1 * x 2 - j_param⁻¹ • (x 2 * x 1) = 0 ∧
        x 3 ^ 2 = x 1 ^ 2 ∧
        x 1 * x 3 - x 3 * x 1 = γ • x 0 ^ 2 := Iff.rfl

/-- Set of defining relators in `FreeAlgebra k (Fin 4)` for the printed presentation of the first
four-generator example. -/
def example41PrintedRelSet (k : Type*) [Field k] (i_unit j_param γ : k) :
    Set (FreeAlgebra k (Fin 4)) :=
  { FreeAlgebra.ι k 0 * FreeAlgebra.ι k 3 + i_unit • (FreeAlgebra.ι k 3 * FreeAlgebra.ι k 0),
    FreeAlgebra.ι k 2 ^ 2 - FreeAlgebra.ι k 0 ^ 2,
    FreeAlgebra.ι k 0 * FreeAlgebra.ι k 2 - FreeAlgebra.ι k 2 * FreeAlgebra.ι k 0 -
      FreeAlgebra.ι k 1 ^ 2,
    FreeAlgebra.ι k 1 * FreeAlgebra.ι k 2 - j_param⁻¹ • (FreeAlgebra.ι k 2 * FreeAlgebra.ι k 1),
    FreeAlgebra.ι k 3 ^ 2 - FreeAlgebra.ι k 1 ^ 2,
    FreeAlgebra.ι k 1 * FreeAlgebra.ι k 3 - FreeAlgebra.ι k 3 * FreeAlgebra.ι k 1 -
      γ • FreeAlgebra.ι k 0 ^ 2 }

/-- Presented quotient algebra `FreeAlgebra k (Fin 4) ⧸ I` corresponding to the printed relations
of the first four-generator example. -/
abbrev example41PrintedQuotient (k : Type*) [Field k] (i_unit j_param γ : k) : Type _ :=
  FreeAlgebra k (Fin 4) ⧸ (TwoSidedIdeal.span (example41PrintedRelSet k i_unit j_param γ)).asIdeal

/-- Canonical generator `x_r` (`r : Fin 4`) in `example41PrintedQuotient k i_unit j_param γ`. -/
noncomputable def example41PrintedGen (k : Type*) [Field k] (i_unit j_param γ : k) (r : Fin 4) :
    example41PrintedQuotient k i_unit j_param γ :=
  Ideal.Quotient.mkₐ k
    (TwoSidedIdeal.span (example41PrintedRelSet k i_unit j_param γ)).asIdeal
    (FreeAlgebra.ι k r)

private lemma mk_example41PrintedRel_eq_zero {k : Type*} [Field k] {i_unit j_param γ : k}
    {z : FreeAlgebra k (Fin 4)} (hz : z ∈ example41PrintedRelSet k i_unit j_param γ) :
    Ideal.Quotient.mkₐ k
      (TwoSidedIdeal.span (example41PrintedRelSet k i_unit j_param γ)).asIdeal z = 0 := by
  rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal]
  exact TwoSidedIdeal.subset_span hz

/-- The canonical generators `example41PrintedGen` satisfy `Example41PrintedRels`. -/
theorem example41PrintedRels_gen (k : Type*) [Field k] (i_unit j_param γ : k) :
    Example41PrintedRels i_unit j_param γ (example41PrintedGen k i_unit j_param γ) := by
  let hmk : ∀ z ∈ example41PrintedRelSet k i_unit j_param γ,
      Ideal.Quotient.mkₐ k
        (TwoSidedIdeal.span (example41PrintedRelSet k i_unit j_param γ)).asIdeal z = 0 :=
    fun z hz ↦ mk_example41PrintedRel_eq_zero hz
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [example41PrintedGen, map_add, map_mul, map_smul] using
      hmk _ (Set.mem_insert _ _)
  · exact sub_eq_zero.mp <| by
      simpa only [example41PrintedGen, map_sub, map_pow] using
        hmk _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  · exact sub_eq_zero.mp <| by
      simpa only [example41PrintedGen, map_sub, map_mul, map_pow] using
        hmk _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  · simpa only [example41PrintedGen, map_sub, map_mul, map_smul] using
      hmk _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
  · exact sub_eq_zero.mp <| by
      simpa only [example41PrintedGen, map_sub, map_pow] using
        hmk _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))))
  · exact sub_eq_zero.mp <| by
      simpa only [example41PrintedGen, map_sub, map_mul, map_smul, map_pow] using
        hmk _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
            (Set.mem_insert_of_mem _ (Set.mem_singleton _))))))

/-- The four degree-`1` generators `example41PrintedGen` are `k`-linearly independent (and hence
nonzero) in `example41PrintedQuotient k i_unit j_param γ`, proved via the quotient lift into
`TrivSqZeroExt k (Fin 4 → k)`. -/
theorem linearIndependent_example41PrintedGen (k : Type*) [Field k] (i_unit j_param γ : k) :
    LinearIndependent k (example41PrintedGen k i_unit j_param γ) := by
  let f : FreeAlgebra k (Fin 4) →ₐ[k] TrivSqZeroExt k (Fin 4 → k) :=
    FreeAlgebra.lift k fun r : Fin 4 ↦ TrivSqZeroExt.inr (Pi.single r (1 : k))
  have hker : ∀ a ∈ (TwoSidedIdeal.span (example41PrintedRelSet k i_unit j_param γ)).asIdeal,
      f a = 0 := by
    intro a ha
    have ha' : a ∈ TwoSidedIdeal.span (example41PrintedRelSet k i_unit j_param γ) :=
      TwoSidedIdeal.mem_asIdeal.mp ha
    clear ha
    induction ha' using TwoSidedIdeal.span_induction with
    | mem z hz =>
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
      · simp [f, FreeAlgebra.lift_ι_apply, TrivSqZeroExt.inr_mul_inr]
      · simp [f, FreeAlgebra.lift_ι_apply, sq, TrivSqZeroExt.inr_mul_inr]
      · simp [f, FreeAlgebra.lift_ι_apply, sq, TrivSqZeroExt.inr_mul_inr]
      · simp [f, FreeAlgebra.lift_ι_apply, TrivSqZeroExt.inr_mul_inr]
      · simp [f, FreeAlgebra.lift_ι_apply, sq, TrivSqZeroExt.inr_mul_inr]
      · simp [f, FreeAlgebra.lift_ι_apply, sq, TrivSqZeroExt.inr_mul_inr]
    | zero => exact map_zero f
    | add _ _ _ _ hu hv => rw [map_add, hu, hv, add_zero]
    | neg _ _ hu => rw [map_neg, hu, neg_zero]
    | left_absorb _ _ _ hu => rw [map_mul, hu, mul_zero]
    | right_absorb _ _ _ hu => rw [map_mul, hu, zero_mul]
  let φ : example41PrintedQuotient k i_unit j_param γ →ₐ[k] TrivSqZeroExt k (Fin 4 → k) :=
    Ideal.Quotient.liftₐ _ f hker
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hφ := congrArg φ hc
  rw [map_sum] at hφ
  have hφ_gen : ∀ r : Fin 4, φ (example41PrintedGen k i_unit j_param γ r) =
      TrivSqZeroExt.inr (Pi.single r (1 : k)) := fun r ↦ by
    change φ (Ideal.Quotient.mkₐ k _ (FreeAlgebra.ι k r)) = _
    dsimp only [φ]
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.liftₐ_apply]
    change Ideal.Quotient.lift _ f.toRingHom hker (Ideal.Quotient.mk _ (FreeAlgebra.ι k r)) = _
    rw [Ideal.Quotient.lift_mk]
    exact FreeAlgebra.lift_ι_apply _ r
  simp_rw [map_smul, hφ_gen, map_zero] at hφ
  exact Fintype.linearIndependent_iff.mp (tszeVec_linearIndependent (k := k) 4) c hφ

/-- Combining `IsGradedSkewCliffordAlgebra` for `(example41Mu, example41M)` with
`Example41PrintedRels` when `2 ≠ 0` and `γ ≠ 0` forces `x_r^2 = 0` for all `r : Fin 4`,
`y_l = 0` for all `l : Fin 4`, zero rank of the `Y`-span, and linear dependence of `y`. -/
theorem example41_collapse_of_printed_and_matrix {k C : Type*} [Field k] [NeZero (2 : k)]
    [Ring C] [Algebra k C] {𝒜 : ℤ → Submodule k C} [GradedAlgebra 𝒜]
    {i_unit j_param γ : k} (hγ : γ ≠ 0) {x y : Fin 4 → C}
    (h : IsGradedSkewCliffordAlgebra k (example41Mu k i_unit j_param) (example41M k γ) 𝒜 x y)
    (hrels : Example41PrintedRels i_unit j_param γ x) :
    (∀ r : Fin 4, x r ^ 2 = 0) ∧
      (∀ l : Fin 4, y l = 0) ∧
      Module.finrank k
        (Submodule.span k
          {c : C | ∃ a b : Fin 4, c = skewCliffordYMatrix (example41M k γ) y a b}) = 0 ∧
      ¬ LinearIndependent k y := by
  have h2 : (2 : k) ≠ 0 := NeZero.ne (2 : k)
  rcases hrels with ⟨_, h20, hx02, _, h31, hx13⟩
  have hdiag : ∀ i : Fin 4, (2 : k) • x i ^ 2 = ∑ l : Fin 4, example41M k γ l i i • y l := by
    intro i
    have hrel := h.skew_rel i i
    rw [h.isSkewParam.diag_eq_one i, one_smul, ← sq, ← two_smul k] at hrel
    exact hrel
  have hy0 : (2 : k) • x 0 ^ 2 = (2 : k) • y 2 := by
    simpa only [Fin.sum_univ_four, example41M_apply, zero_smul, zero_add, add_zero] using hdiag 0
  have hy1 : (2 : k) • x 1 ^ 2 = (2 : k) • y 3 := by
    simpa only [Fin.sum_univ_four, example41M_apply, zero_smul, zero_add, add_zero] using hdiag 1
  have hy2 : (2 : k) • x 2 ^ 2 = (2 : k) • y 0 := by
    simpa only [Fin.sum_univ_four, example41M_apply, zero_smul, zero_add, add_zero] using hdiag 2
  have hy3 : (2 : k) • x 3 ^ 2 = (2 : k) • y 1 := by
    simpa only [Fin.sum_univ_four, example41M_apply, zero_smul, zero_add, add_zero] using hdiag 3
  have hy0_eq : y 0 = x 0 ^ 2 :=
    smul_right_injective C h2 (by dsimp only; rw [← hy2, h20])
  have hy2_eq : y 2 = x 0 ^ 2 :=
    smul_right_injective C h2 (by dsimp only; exact hy0.symm)
  have hy1_eq : y 1 = x 1 ^ 2 :=
    smul_right_injective C h2 (by dsimp only; rw [← hy3, h31])
  have hy3_eq : y 3 = x 1 ^ 2 :=
    smul_right_injective C h2 (by dsimp only; exact hy1.symm)
  have hx02_mat : x 0 * x 2 - x 2 * x 0 = y 1 + y 3 := by
    have hrel02 := h.skew_rel 0 2
    simp only [Fin.sum_univ_four, example41Mu_apply, example41M_apply, neg_one_smul,
      ← sub_eq_add_neg, zero_smul, one_smul, zero_add, add_zero] at hrel02
    exact hrel02
  have hx13_mat : x 1 * x 3 - x 3 * x 1 = γ • y 0 + γ • y 2 := by
    have hrel13 := h.skew_rel 1 3
    simp only [Fin.sum_univ_four, example41Mu_apply, example41M_apply, neg_one_smul,
      ← sub_eq_add_neg, zero_smul, add_zero] at hrel13
    exact hrel13
  have hx1_zero : x 1 ^ 2 = 0 := by
    have h1 : x 1 ^ 2 = (2 : k) • x 1 ^ 2 := by
      calc
        x 1 ^ 2 = x 0 * x 2 - x 2 * x 0 := hx02.symm
        _ = y 1 + y 3 := hx02_mat
        _ = x 1 ^ 2 + x 1 ^ 2 := by rw [hy1_eq, hy3_eq]
        _ = (2 : k) • x 1 ^ 2 := (two_smul k _).symm
    have hsub : (2 : k) • x 1 ^ 2 - (1 : k) • x 1 ^ 2 = 0 := by
      rw [one_smul, sub_eq_zero]; exact h1.symm
    have h1' : (1 : k) • x 1 ^ 2 = 0 := by
      rwa [← sub_smul, show (2 : k) - 1 = 1 by ring] at hsub
    rwa [one_smul] at h1'
  have hx0_zero : x 0 ^ 2 = 0 := by
    have h1 : γ • x 0 ^ 2 = (2 * γ) • x 0 ^ 2 := by
      calc
        γ • x 0 ^ 2 = x 1 * x 3 - x 3 * x 1 := hx13.symm
        _ = γ • y 0 + γ • y 2 := hx13_mat
        _ = γ • x 0 ^ 2 + γ • x 0 ^ 2 := by rw [hy0_eq, hy2_eq]
        _ = (2 : k) • (γ • x 0 ^ 2) := (two_smul k _).symm
        _ = (2 * γ) • x 0 ^ 2 := smul_smul 2 γ _
    have hsub : (2 * γ) • x 0 ^ 2 - γ • x 0 ^ 2 = 0 := by
      rw [sub_eq_zero]; exact h1.symm
    have h2' : γ • x 0 ^ 2 = 0 := by
      rwa [← sub_smul, show 2 * γ - γ = γ by ring] at hsub
    exact smul_right_injective C hγ (by dsimp only; rwa [smul_zero])
  have hx_all : ∀ r : Fin 4, x r ^ 2 = 0 := fun r ↦ by
    fin_cases r
    · exact hx0_zero
    · exact hx1_zero
    · exact h20.trans hx0_zero
    · exact h31.trans hx1_zero
  have hy_all : ∀ l : Fin 4, y l = 0 := fun l ↦ by
    fin_cases l
    · exact hy0_eq.trans hx0_zero
    · exact hy1_eq.trans hx1_zero
    · exact hy2_eq.trans hx0_zero
    · exact hy3_eq.trans hx1_zero
  have hY0 : Submodule.span k
      {c : C | ∃ a b : Fin 4, c = skewCliffordYMatrix (example41M k γ) y a b} = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro _ ⟨a, b, rfl⟩
    rw [skewCliffordYMatrix_apply]
    exact Finset.sum_eq_zero fun l _ ↦ by rw [hy_all l, smul_zero]
  refine ⟨hx_all, hy_all, by rw [hY0, finrank_bot], fun hli ↦ hli.ne_zero 0 (hy_all 0)⟩

/-- Non-vacuous `Nontrivial` witness over `ℂ` on `TrivSqZeroExt ℂ (Fin 4 → ℂ)` showing that the
joint hypotheses of `example41_collapse_of_printed_and_matrix` are satisfiable with `ℂ`-linearly
independent generators `x`. -/
theorem example41_collapse_nonvacuous_complex :
    let C := TrivSqZeroExt ℂ (Fin 4 → ℂ)
    let x : Fin 4 → C := fun r ↦ TrivSqZeroExt.inr (Pi.single r (1 : ℂ))
    let y : Fin 4 → C := fun _ ↦ (0 : C)
    Nontrivial C ∧
      (∃ (𝒜 : ℤ → Submodule ℂ C) (_ : GradedAlgebra 𝒜),
        IsGradedSkewCliffordAlgebra ℂ (example41Mu ℂ Complex.I Complex.I)
          (example41M ℂ 1) 𝒜 x y) ∧
      Example41PrintedRels Complex.I Complex.I (1 : ℂ) x ∧
      LinearIndependent ℂ x := by
  dsimp only
  have hGSCA := exists_grading_tsze_skewClifford
    (isSkewParamMatrix_example41Mu Complex.I_sq (Or.inl rfl))
    (isMuSymmetric_example41M Complex.I Complex.I 1)
  have hrels : Example41PrintedRels Complex.I Complex.I (1 : ℂ)
      (fun r : Fin 4 ↦
        (TrivSqZeroExt.inr (Pi.single r (1 : ℂ)) : TrivSqZeroExt ℂ (Fin 4 → ℂ))) := by
    simp [Example41PrintedRels, sq, TrivSqZeroExt.inr_mul_inr]
  exact ⟨inferInstance, hGSCA, hrels, tszeVec_linearIndependent 4⟩

/-- Over any field of characteristic not `2`, `example41M k γ` is never simultaneously
diagonalizable by congruence under `GL_4(k)`, since `example41M k γ 1` is not symmetric. -/
theorem example41_not_congruenceDiag (k : Type*) [Field k] [NeZero (2 : k)] (γ : k) :
    ¬ ∃ P : Matrix.GeneralLinearGroup (Fin 4) k,
      ∀ l : Fin 4, (congruentMatrices P (example41M k γ) l).IsDiag := by
  have hne : example41M k γ 1 0 2 ≠ example41M k γ 1 2 0 := by
    simp only [example41M_apply]
    intro heq
    have h2 : (2 : k) = 0 := by linear_combination heq
    exact NeZero.ne (2 : k) h2
  exact not_congruenceDiag_of_not_isSymm hne

/-- Over any field of characteristic not `2`, `example41M k γ` fails the twisted exterior
differential compatibility condition on `QuantumAffineSpace (cliffordToQuantumParam μ)`. -/
theorem example41_exteriorDiff_obstruction {k : Type*} [Field k] [NeZero (2 : k)]
    {i_unit j_param : k} (hi : i_unit ^ 2 = -1) (hj : j_param = i_unit ∨ j_param = -i_unit)
    (γ : k) :
    let q := cliffordToQuantumParam (example41Mu k i_unit j_param)
    ¬ (∀ i j : Fin 4, i < j →
      exteriorDiff q (TwistedExteriorAlgebra.ιForm q
        (∑ l : Fin 4, example41M k γ l i j • (QuantumAffineSpace.gen l) ^ 2)) = 0) := by
  dsimp only
  have hskew := isSkewParamMatrix_example41Mu hi hj
  intro h
  have hDiag : ∀ l : Fin 4, (example41M k γ l).IsDiag :=
    (exteriorDiff_skewCliffordRel_eq_zero_iff_isDiag hskew
      (isMuSymmetric_example41M i_unit j_param γ)).mp fun i j hij ↦ by
      rw [map_sub, map_sub, exteriorDiff_skewRel_eq_zero hskew (ne_of_lt hij), zero_sub,
        neg_eq_zero]
      exact h i j hij
  have h02 : example41M k γ 1 0 2 = 1 := example41M_apply k γ 1 0 2
  exact one_ne_zero (h02.symm.trans (hDiag 1 (by decide : (0 : Fin 4) ≠ 2)))

end Example41

/-! ### 2. Second Four-Generator Example (`\label{examples}`, Second Example) -/

section Example42

/-- Printed defining relations on generators `x : Fin 4 → C` for the second four-generator
example. -/
@[expose] def Example42PrintedRels {k C : Type*} [Field k] [Ring C] [Algebra k C]
    (α₁ β₁ α₂ β₂ : k) (x : Fin 4 → C) : Prop :=
  x 0 * x 2 + x 2 * x 0 = β₂ • x 1 ^ 2 ∧
    x 1 * x 2 - x 2 * x 1 = 0 ∧
    x 0 * x 3 + x 3 * x 0 = α₂ • x 2 ^ 2 ∧
    α₁ • x 2 ^ 2 + β₁ • x 1 ^ 2 = x 0 ^ 2 ∧
    x 1 * x 3 + x 3 * x 1 = x 2 ^ 2 ∧
    x 1 ^ 2 = x 3 ^ 2

/-- Definitional unfolding of `Example42PrintedRels`. -/
theorem example42PrintedRels_def {k C : Type*} [Field k] [Ring C] [Algebra k C]
    (α₁ β₁ α₂ β₂ : k) (x : Fin 4 → C) :
    Example42PrintedRels α₁ β₁ α₂ β₂ x =
      (x 0 * x 2 + x 2 * x 0 = β₂ • x 1 ^ 2 ∧
        x 1 * x 2 - x 2 * x 1 = 0 ∧
        x 0 * x 3 + x 3 * x 0 = α₂ • x 2 ^ 2 ∧
        α₁ • x 2 ^ 2 + β₁ • x 1 ^ 2 = x 0 ^ 2 ∧
        x 1 * x 3 + x 3 * x 1 = x 2 ^ 2 ∧
        x 1 ^ 2 = x 3 ^ 2) := rfl

@[simp, grind =]
theorem example42PrintedRels_iff {k C : Type*} [Field k] [Ring C] [Algebra k C]
    (α₁ β₁ α₂ β₂ : k) (x : Fin 4 → C) :
    Example42PrintedRels α₁ β₁ α₂ β₂ x ↔
      x 0 * x 2 + x 2 * x 0 = β₂ • x 1 ^ 2 ∧
        x 1 * x 2 - x 2 * x 1 = 0 ∧
        x 0 * x 3 + x 3 * x 0 = α₂ • x 2 ^ 2 ∧
        α₁ • x 2 ^ 2 + β₁ • x 1 ^ 2 = x 0 ^ 2 ∧
        x 1 * x 3 + x 3 * x 1 = x 2 ^ 2 ∧
        x 1 ^ 2 = x 3 ^ 2 := Iff.rfl

/-- Combining `IsGradedSkewCliffordAlgebra` for `(example42Mu, example42M)` with
`Example42PrintedRels` when `2 ≠ 0`, `α₁ ≠ 0`, and `β₁ ≠ 0` forces `y 1 = x 1 ^ 2`,
`y 2 = x 2 ^ 2`, `y 3 = y 1`, `y 0 = α₁ • y 2 + β₁ • y 1`, linear dependence of `y`, and
`finrank ≤ 2` for both the `y`-span and the `Y`-span. -/
theorem example42_y_dependent_and_finrank_le_two {k C : Type*} [Field k] [NeZero (2 : k)]
    [Ring C] [Algebra k C] {𝒜 : ℤ → Submodule k C} [GradedAlgebra 𝒜]
    {α₁ β₁ α₂ β₂ sgn : k} (hα₁ : α₁ ≠ 0) (hβ₁ : β₁ ≠ 0) {x y : Fin 4 → C}
    (h : IsGradedSkewCliffordAlgebra k (example42Mu k) (example42M k α₁ β₁ α₂ β₂ sgn) 𝒜 x y)
    (hrels : Example42PrintedRels α₁ β₁ α₂ β₂ x) :
    y 1 = x 1 ^ 2 ∧
      y 2 = x 2 ^ 2 ∧
      y 3 = y 1 ∧
      y 0 = α₁ • y 2 + β₁ • y 1 ∧
      ¬ LinearIndependent k y ∧
      Module.finrank k (Submodule.span k (Set.range y)) ≤ 2 ∧
      Module.finrank k
        (Submodule.span k
          {c : C | ∃ a b : Fin 4,
            c = skewCliffordYMatrix (example42M k α₁ β₁ α₂ β₂ sgn) y a b}) ≤ 2 := by
  have h2 : (2 : k) ≠ 0 := NeZero.ne (2 : k)
  rcases hrels with ⟨_, _, _, hx0_sq, hx13, _⟩
  have hdiag : ∀ i : Fin 4,
      (2 : k) • x i ^ 2 = ∑ l : Fin 4, example42M k α₁ β₁ α₂ β₂ sgn l i i • y l := by
    intro i
    have hrel := h.skew_rel i i
    rw [h.isSkewParam.diag_eq_one i, one_smul, ← sq, ← two_smul k] at hrel
    exact hrel
  have hd0 : (2 : k) • x 0 ^ 2 = (2 * β₁) • y 1 + (2 * α₁) • y 2 := by
    simpa only [Fin.sum_univ_four, example42M_apply, zero_smul, zero_add, add_zero] using hdiag 0
  have hd1 : (2 : k) • x 1 ^ 2 = (2 : k) • y 3 := by
    simpa only [Fin.sum_univ_four, example42M_apply, zero_smul, zero_add, add_zero] using hdiag 1
  have hd2 : (2 : k) • x 2 ^ 2 = (2 * α₁⁻¹) • y 0 + (-2 * α₁⁻¹ * β₁) • y 1 := by
    simpa only [Fin.sum_univ_four, example42M_apply, zero_smul, zero_add, add_zero] using hdiag 2
  have hy3_x1 : y 3 = x 1 ^ 2 :=
    smul_right_injective C h2 (by dsimp only; exact hd1.symm)
  have hx13_mat : x 1 * x 3 + x 3 * x 1 = y 2 := by
    have hrel13 := h.skew_rel 1 3
    simp only [Fin.sum_univ_four, example42Mu_apply, example42M_apply, one_smul, zero_smul,
      zero_add, add_zero] at hrel13
    exact hrel13
  have hy2_eq : y 2 = x 2 ^ 2 := hx13_mat.symm.trans hx13
  have hx0_eq : x 0 ^ 2 = β₁ • y 1 + α₁ • y 2 := by
    apply smul_right_injective C h2
    dsimp only
    rw [hd0, smul_add, smul_smul, smul_smul]
  have hy1_eq : y 1 = x 1 ^ 2 := by
    apply smul_right_injective C hβ₁
    dsimp only
    have hsub : β₁ • y 1 + α₁ • x 2 ^ 2 = β₁ • x 1 ^ 2 + α₁ • x 2 ^ 2 := by
      calc
        β₁ • y 1 + α₁ • x 2 ^ 2 = β₁ • y 1 + α₁ • y 2 := by rw [hy2_eq]
        _ = x 0 ^ 2 := hx0_eq.symm
        _ = α₁ • x 2 ^ 2 + β₁ • x 1 ^ 2 := hx0_sq.symm
        _ = β₁ • x 1 ^ 2 + α₁ • x 2 ^ 2 := add_comm _ _
    exact add_right_cancel hsub
  have hy3_eq : y 3 = y 1 := hy3_x1.trans hy1_eq.symm
  have hy0_eq : y 0 = α₁ • y 2 + β₁ • y 1 := by
    apply smul_right_injective C (mul_ne_zero h2 (inv_ne_zero hα₁))
    dsimp only
    have hmul : (2 * α₁⁻¹) • y 0 = (2 : k) • x 2 ^ 2 - (-2 * α₁⁻¹ * β₁) • y 1 :=
      eq_sub_of_add_eq hd2.symm
    have hcoeff : 2 * α₁⁻¹ * α₁ = 2 := by
      rw [mul_assoc, inv_mul_cancel₀ hα₁, mul_one]
    rw [hmul, hy2_eq, smul_add, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul,
      hcoeff, show -(-2 * α₁⁻¹ * β₁) = 2 * α₁⁻¹ * β₁ by ring]
  have hnot_li : ¬ LinearIndependent k y := by
    intro hli
    let c : Fin 4 → k := fun l ↦
      match l with | 0 => 1 | 1 => -β₁ | 2 => -α₁ | 3 => 0
    have hc : ∑ l : Fin 4, c l • y l = 0 := by
      simp only [Fin.sum_univ_four, c, one_smul, neg_smul, zero_smul, add_zero, hy0_eq]
      abel
    have hc0 := Fintype.linearIndependent_iff.mp hli c hc 0
    exact one_ne_zero hc0
  let v : Fin 2 → C := fun i ↦ if i = 0 then y 1 else y 2
  let f : (Fin 2 → k) →ₗ[k] C :=
    { toFun := fun c ↦ ∑ i : Fin 2, c i • v i
      map_add' := fun c d ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  have hle : Submodule.span k (Set.range y) ≤ LinearMap.range f := by
    rw [Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    fin_cases l
    · refine ⟨fun i ↦ if i = 0 then β₁ else α₁, ?_⟩
      simp [f, v, Fin.sum_univ_two, hy0_eq, add_comm]
    · refine ⟨Pi.single 0 1, ?_⟩
      simp [f, v, Fin.sum_univ_two]
    · refine ⟨Pi.single 1 1, ?_⟩
      simp [f, v, Fin.sum_univ_two]
    · refine ⟨Pi.single 0 1, ?_⟩
      simp [f, v, Fin.sum_univ_two, hy3_eq]
  have hfin_y : Module.finrank k (Submodule.span k (Set.range y)) ≤ 2 := by
    have h1 := Submodule.finrank_mono hle
    have h2' := LinearMap.finrank_range_le f
    rw [Module.finrank_fin_fun] at h2'
    exact h1.trans h2'
  have hfin_Y : Module.finrank k
      (Submodule.span k
        {c : C | ∃ a b : Fin 4,
          c = skewCliffordYMatrix (example42M k α₁ β₁ α₂ β₂ sgn) y a b}) ≤ 2 :=
    (finrank_span_Y_le_of_span_y _ y).trans hfin_y
  exact ⟨hy1_eq, hy2_eq, hy3_eq, hy0_eq, hnot_li, hfin_y, hfin_Y⟩

/-- Non-vacuous `Nontrivial` witness over `ℚ` on `TrivSqZeroExt ℚ (Fin 4 → ℚ)` satisfying all
printed parameter constraints, `IsGradedSkewCliffordAlgebra`, `Example42PrintedRels`, and
`LinearIndependent ℚ x`. -/
theorem example42_dependent_nonvacuous_rat :
    let C := TrivSqZeroExt ℚ (Fin 4 → ℚ)
    let x : Fin 4 → C := fun r ↦ TrivSqZeroExt.inr (Pi.single r (1 : ℚ))
    let y : Fin 4 → C := fun _ ↦ (0 : C)
    (0 : ℚ) * (0 - 1) = 0 ∧
      ((1 : ℚ) ^ 2 + 0 ^ 2 * 1) * (1 ^ 2 + 0 ^ 2 * 1) ≠ 0 ∧
      (1 : ℚ) ≠ 0 ∧
      Nontrivial C ∧
      (∃ (𝒜 : ℤ → Submodule ℚ C) (_ : GradedAlgebra 𝒜),
        IsGradedSkewCliffordAlgebra ℚ (example42Mu ℚ) (example42M ℚ 1 1 0 0 1) 𝒜 x y) ∧
      Example42PrintedRels (1 : ℚ) 1 0 0 x ∧
      LinearIndependent ℚ x := by
  dsimp only
  have hGSCA := exists_grading_tsze_skewClifford
    (isSkewParamMatrix_example42Mu ℚ)
    (isMuSymmetric_example42M (1 : ℚ) 1 0 0 1)
  have hrels : Example42PrintedRels (1 : ℚ) 1 0 0
      (fun r : Fin 4 ↦
        (TrivSqZeroExt.inr (Pi.single r (1 : ℚ)) : TrivSqZeroExt ℚ (Fin 4 → ℚ))) := by
    simp [Example42PrintedRels, sq, TrivSqZeroExt.inr_mul_inr]
  exact ⟨by norm_num, by norm_num, one_ne_zero, inferInstance, hGSCA, hrels,
    tszeVec_linearIndependent 4⟩

/-- Over any field of characteristic not `2`, whenever `α₁ ≠ 0` and `β₁ ≠ 0`, `example42M` is never
simultaneously diagonalizable by congruence under `GL_4(k)` (even when `α₂ = β₂ = 0`). -/
theorem example42_not_congruenceDiag {k : Type*} [Field k] [NeZero (2 : k)]
    {α₁ β₁ : k} (hα₁ : α₁ ≠ 0) (hβ₁ : β₁ ≠ 0) (α₂ β₂ sgn : k) :
    ¬ ∃ P : Matrix.GeneralLinearGroup (Fin 4) k,
      ∀ l : Fin 4, (congruentMatrices P (example42M k α₁ β₁ α₂ β₂ sgn) l).IsDiag := by
  have h2 : (2 : k) ≠ 0 := NeZero.ne (2 : k)
  rintro ⟨P, hDiag⟩
  have hrank : ∀ a b : Fin 4,
      example42M k α₁ β₁ α₂ β₂ sgn 3 a b = if a = 1 ∧ b = 1 then 2 else 0 := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [example42M_apply]
  rcases exists_rankOne_null_vec hrank P hDiag with ⟨v, hv1, hnull⟩
  have hv2 : v 2 = 0 := by
    have h0 := hnull 0 2 (by decide)
    simp only [Fin.sum_univ_four, example42M_apply, zero_mul, zero_add, add_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero h2 (inv_ne_zero hα₁))
  have hv3 : v 3 = 0 := by
    have h0 := hnull 0 3 (by decide)
    simp only [Fin.sum_univ_four, example42M_apply, zero_mul, zero_add, add_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero h2 (inv_ne_zero hβ₁))
  have hv0 : v 0 = 0 := by
    have h0 := hnull 1 0 (by decide)
    simp only [Fin.sum_univ_four, example42M_apply, hv2, mul_zero, zero_mul, add_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero h2 hβ₁)
  have hv1_zero : v 1 = 0 := by
    have h0 := hnull 2 3 (by decide)
    simp only [Fin.sum_univ_four, example42M_apply, hv0, hv3, mul_zero, zero_mul, zero_add,
      add_zero, one_mul] at h0
    exact h0
  exact hv1 hv1_zero

/-- Over any field of characteristic not `2`, `example42M` fails the twisted exterior differential
compatibility condition on `QuantumAffineSpace (cliffordToQuantumParam (example42Mu k))`. -/
theorem example42_exteriorDiff_obstruction {k : Type*} [Field k] [NeZero (2 : k)]
    (α₁ β₁ α₂ β₂ sgn : k) :
    let q := cliffordToQuantumParam (example42Mu k)
    ¬ (∀ i j : Fin 4, i < j →
      exteriorDiff q (TwistedExteriorAlgebra.ιForm q
        (∑ l : Fin 4,
          example42M k α₁ β₁ α₂ β₂ sgn l i j • (QuantumAffineSpace.gen l) ^ 2)) = 0) := by
  dsimp only
  have hskew := isSkewParamMatrix_example42Mu k
  intro h
  have hDiag : ∀ l : Fin 4, (example42M k α₁ β₁ α₂ β₂ sgn l).IsDiag :=
    (exteriorDiff_skewCliffordRel_eq_zero_iff_isDiag hskew
      (isMuSymmetric_example42M α₁ β₁ α₂ β₂ sgn)).mp fun i j hij ↦ by
      rw [map_sub, map_sub, exteriorDiff_skewRel_eq_zero hskew (ne_of_lt hij), zero_sub,
        neg_eq_zero]
      exact h i j hij
  have h13 : example42M k α₁ β₁ α₂ β₂ sgn 2 1 3 = 1 :=
    example42M_apply k α₁ β₁ α₂ β₂ sgn 2 1 3
  exact one_ne_zero (h13.symm.trans (hDiag 2 (by decide : (1 : Fin 4) ≠ 3)))

end Example42

/-! ### 3. Third Four-Generator Example (`\label{examples}`, Third Example) -/

section Example43

/-- Printed defining relations on generators `x : Fin 4 → C` for the third four-generator
example. -/
@[expose] def Example43PrintedRels {k C : Type*} [Field k] [Ring C] [Algebra k C]
    (μ₁₄ sgn : k) (x : Fin 4 → C) : Prop :=
  x 0 * x 2 + (sgn * μ₁₄) • (x 2 * x 0) = 0 ∧
    x 2 * x 3 + (μ₁₄ ^ 2) • (x 3 * x 2) = 0 ∧
    x 1 * x 2 + x 2 * x 1 = -x 3 ^ 2 ∧
    x 0 * x 3 + μ₁₄ • (x 3 * x 0) = 0 ∧
    x 1 * x 3 + (μ₁₄ ^ 2) • (x 3 * x 1) = -x 0 ^ 2 ∧
    x 1 ^ 2 = x 3 ^ 2

/-- Definitional unfolding of `Example43PrintedRels`. -/
theorem example43PrintedRels_def {k C : Type*} [Field k] [Ring C] [Algebra k C]
    (μ₁₄ sgn : k) (x : Fin 4 → C) :
    Example43PrintedRels μ₁₄ sgn x =
      (x 0 * x 2 + (sgn * μ₁₄) • (x 2 * x 0) = 0 ∧
        x 2 * x 3 + (μ₁₄ ^ 2) • (x 3 * x 2) = 0 ∧
        x 1 * x 2 + x 2 * x 1 = -x 3 ^ 2 ∧
        x 0 * x 3 + μ₁₄ • (x 3 * x 0) = 0 ∧
        x 1 * x 3 + (μ₁₄ ^ 2) • (x 3 * x 1) = -x 0 ^ 2 ∧
        x 1 ^ 2 = x 3 ^ 2) := rfl

@[simp, grind =]
theorem example43PrintedRels_iff {k C : Type*} [Field k] [Ring C] [Algebra k C]
    (μ₁₄ sgn : k) (x : Fin 4 → C) :
    Example43PrintedRels μ₁₄ sgn x ↔
      x 0 * x 2 + (sgn * μ₁₄) • (x 2 * x 0) = 0 ∧
        x 2 * x 3 + (μ₁₄ ^ 2) • (x 3 * x 2) = 0 ∧
        x 1 * x 2 + x 2 * x 1 = -x 3 ^ 2 ∧
        x 0 * x 3 + μ₁₄ • (x 3 * x 0) = 0 ∧
        x 1 * x 3 + (μ₁₄ ^ 2) • (x 3 * x 1) = -x 0 ^ 2 ∧
        x 1 ^ 2 = x 3 ^ 2 := Iff.rfl

/-- Because `example43M k μ₁₄ 2 = 0`, the `Y`-span of `example43M k μ₁₄` has `k`-dimension at most
`3` for every `μ₁₄ : k` and every `y : Fin 4 → C`. -/
theorem example43_finrank_Y_le_three {k C : Type*} [Field k] [AddCommGroup C] [Module k C]
    (μ₁₄ : k) (y : Fin 4 → C) :
    Module.finrank k
        (Submodule.span k
          {c : C | ∃ a b : Fin 4, c = skewCliffordYMatrix (example43M k μ₁₄) y a b}) ≤ 3 := by
  let v : Fin 3 → C := fun i ↦
    match i with | 0 => y 0 | 1 => y 1 | 2 => y 3
  let f : (Fin 3 → k) →ₗ[k] C :=
    { toFun := fun c ↦ ∑ i : Fin 3, c i • v i
      map_add' := fun c d ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  have hle : Submodule.span k
      {c : C | ∃ a b : Fin 4, c = skewCliffordYMatrix (example43M k μ₁₄) y a b} ≤
      LinearMap.range f := by
    rw [Submodule.span_le]
    rintro _ ⟨a, b, rfl⟩
    refine ⟨fun i ↦ match i with
      | 0 => example43M k μ₁₄ 0 a b
      | 1 => example43M k μ₁₄ 1 a b
      | 2 => example43M k μ₁₄ 3 a b, ?_⟩
    rw [skewCliffordYMatrix_apply, Fin.sum_univ_four, example43M_two_eq_zero,
      Matrix.zero_apply, zero_smul, add_zero]
    dsimp only [f]
    rw [LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_three]
  have h1 := Submodule.finrank_mono hle
  have h2 := LinearMap.finrank_range_le f
  rw [Module.finrank_fin_fun] at h2
  exact h1.trans h2

/-- In characteristic not `2`, any `IsGradedSkewCliffordAlgebra` for `(example43Mu, example43M)`
forces `x_0^2 = 0` and `x_2^2 = 0` directly from the zero diagonal columns of `example43M`. -/
theorem example43_sq_zero_of_isGradedSkewCliffordAlgebra {k C : Type*} [Field k] [NeZero (2 : k)]
    [Ring C] [Algebra k C] {𝒜 : ℤ → Submodule k C} [GradedAlgebra 𝒜]
    {μ₁₄ sgn : k} {x y : Fin 4 → C}
    (h : IsGradedSkewCliffordAlgebra k (example43Mu k μ₁₄ sgn) (example43M k μ₁₄) 𝒜 x y) :
    x 0 ^ 2 = 0 ∧ x 2 ^ 2 = 0 := by
  have h2 : (2 : k) ≠ 0 := NeZero.ne (2 : k)
  have hdiag : ∀ i : Fin 4, (2 : k) • x i ^ 2 = ∑ l : Fin 4, example43M k μ₁₄ l i i • y l := by
    intro i
    have hrel := h.skew_rel i i
    rw [h.isSkewParam.diag_eq_one i, one_smul, ← sq, ← two_smul k] at hrel
    exact hrel
  have hx0 : (2 : k) • x 0 ^ 2 = 0 := by
    simpa only [Fin.sum_univ_four, example43M_apply, zero_smul, add_zero] using hdiag 0
  have hx2 : (2 : k) • x 2 ^ 2 = 0 := by
    simpa only [Fin.sum_univ_four, example43M_apply, zero_smul, add_zero] using hdiag 2
  exact ⟨smul_right_injective C h2 (by dsimp only; rwa [smul_zero]),
    smul_right_injective C h2 (by dsimp only; rwa [smul_zero])⟩

/-- Combining `IsGradedSkewCliffordAlgebra` for `(example43Mu, example43M)` with
`Example43PrintedRels` in characteristic not `2` forces `x_0^2 = 0`, `x_2^2 = 0`, `y_0 = 0`,
`y_1 = y_3`, linear dependence of `y`, and `Y`-span rank at most `1`. -/
theorem example43_collapse_of_printed_and_matrix {k C : Type*} [Field k] [NeZero (2 : k)]
    [Ring C] [Algebra k C] {𝒜 : ℤ → Submodule k C} [GradedAlgebra 𝒜]
    {μ₁₄ sgn : k} {x y : Fin 4 → C}
    (h : IsGradedSkewCliffordAlgebra k (example43Mu k μ₁₄ sgn) (example43M k μ₁₄) 𝒜 x y)
    (hrels : Example43PrintedRels μ₁₄ sgn x) :
    x 0 ^ 2 = 0 ∧
      x 2 ^ 2 = 0 ∧
      y 0 = 0 ∧
      y 1 = y 3 ∧
      ¬ LinearIndependent k y ∧
      Module.finrank k
        (Submodule.span k
          {c : C | ∃ a b : Fin 4, c = skewCliffordYMatrix (example43M k μ₁₄) y a b}) ≤ 1 := by
  have h2 : (2 : k) ≠ 0 := NeZero.ne (2 : k)
  rcases example43_sq_zero_of_isGradedSkewCliffordAlgebra h with ⟨hx0, hx2⟩
  rcases hrels with ⟨_, _, hx12, _, hx13, _⟩
  have hd1 : (2 : k) • x 1 ^ 2 = (2 : k) • y 3 := by
    have hrel := h.skew_rel 1 1
    rw [h.isSkewParam.diag_eq_one 1, one_smul, ← sq, ← two_smul k] at hrel
    simpa only [Fin.sum_univ_four, example43M_apply, zero_smul, zero_add] using hrel
  have hd3 : (2 : k) • x 3 ^ 2 = (2 : k) • y 1 := by
    have hrel := h.skew_rel 3 3
    rw [h.isSkewParam.diag_eq_one 3, one_smul, ← sq, ← two_smul k] at hrel
    simpa only [Fin.sum_univ_four, example43M_apply, zero_smul, zero_add, add_zero] using hrel
  have hy3_x1 : y 3 = x 1 ^ 2 := smul_right_injective C h2 (by dsimp only; exact hd1.symm)
  have hy1_x3 : y 1 = x 3 ^ 2 := smul_right_injective C h2 (by dsimp only; exact hd3.symm)
  have hx12_mat : x 1 * x 2 + x 2 * x 1 = -y 3 := by
    have hrel12 := h.skew_rel 1 2
    simp only [Fin.sum_univ_four, example43Mu_apply, example43M_apply, one_smul, zero_smul,
      zero_add, neg_one_smul] at hrel12
    exact hrel12
  have hx13_mat : x 1 * x 3 + (μ₁₄ ^ 2) • (x 3 * x 1) = -y 0 := by
    have hrel13 := h.skew_rel 1 3
    simp only [Fin.sum_univ_four, example43Mu_apply, example43M_apply, zero_smul, add_zero,
      neg_one_smul] at hrel13
    exact hrel13
  have hy3_x3 : y 3 = x 3 ^ 2 := neg_injective (hx12_mat.symm.trans hx12)
  have hy0_eq : y 0 = 0 := by
    have hneg : -y 0 = 0 := (hx13_mat.symm.trans hx13).trans (by rw [hx0, neg_zero])
    exact neg_injective (hneg.trans neg_zero.symm)
  have hy13 : y 1 = y 3 := hy1_x3.trans hy3_x3.symm
  have hnot_li : ¬ LinearIndependent k y := by
    intro hli
    let c : Fin 4 → k := fun l ↦
      match l with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => -1
    have hc : ∑ l : Fin 4, c l • y l = 0 := by
      simp [Fin.sum_univ_four, c, hy13]
    exact one_ne_zero (Fintype.linearIndependent_iff.mp hli c hc 1)
  let f : (Fin 1 → k) →ₗ[k] C :=
    { toFun := fun c ↦ c 0 • y 1
      map_add' := fun c d ↦ by simp [add_smul]
      map_smul' := fun r c ↦ by simp [mul_smul] }
  have hle : Submodule.span k
      {c : C | ∃ a b : Fin 4, c = skewCliffordYMatrix (example43M k μ₁₄) y a b} ≤
      LinearMap.range f := by
    rw [Submodule.span_le]
    rintro _ ⟨a, b, rfl⟩
    refine ⟨fun _ ↦ example43M k μ₁₄ 1 a b + example43M k μ₁₄ 3 a b, ?_⟩
    rw [skewCliffordYMatrix_apply, Fin.sum_univ_four]
    simp [f, example43M_two_eq_zero, hy0_eq, hy13, add_smul]
  have hfin_Y : Module.finrank k
      (Submodule.span k
        {c : C | ∃ a b : Fin 4, c = skewCliffordYMatrix (example43M k μ₁₄) y a b}) ≤ 1 := by
    have h1 := Submodule.finrank_mono hle
    have h2' := LinearMap.finrank_range_le f
    rw [Module.finrank_fin_fun] at h2'
    exact h1.trans h2'
  exact ⟨hx0, hx2, hy0_eq, hy13, hnot_li, hfin_Y⟩

/-- Non-vacuous `Nontrivial` witness over `ℚ` on `TrivSqZeroExt ℚ (Fin 4 → ℚ)` satisfying
`IsGradedSkewCliffordAlgebra`, `Example43PrintedRels`, and `LinearIndependent ℚ x`. -/
theorem example43_collapse_nonvacuous_rat :
    let C := TrivSqZeroExt ℚ (Fin 4 → ℚ)
    let x : Fin 4 → C := fun r ↦ TrivSqZeroExt.inr (Pi.single r (1 : ℚ))
    let y : Fin 4 → C := fun _ ↦ (0 : C)
    Nontrivial C ∧
      (∃ (𝒜 : ℤ → Submodule ℚ C) (_ : GradedAlgebra 𝒜),
        IsGradedSkewCliffordAlgebra ℚ (example43Mu ℚ 1 1) (example43M ℚ 1) 𝒜 x y) ∧
      Example43PrintedRels (1 : ℚ) 1 x ∧
      LinearIndependent ℚ x := by
  dsimp only
  have hGSCA := exists_grading_tsze_skewClifford
    (isSkewParamMatrix_example43Mu (one_pow 2) (Or.inl rfl))
    (isMuSymmetric_example43M one_ne_zero (1 : ℚ))
  have hrels : Example43PrintedRels (1 : ℚ) 1
      (fun r : Fin 4 ↦
        (TrivSqZeroExt.inr (Pi.single r (1 : ℚ)) : TrivSqZeroExt ℚ (Fin 4 → ℚ))) := by
    simp [Example43PrintedRels, sq, TrivSqZeroExt.inr_mul_inr]
  exact ⟨inferInstance, hGSCA, hrels, tszeVec_linearIndependent 4⟩

/-- Over any field of characteristic not `2`, `example43M k μ₁₄` is never simultaneously
diagonalizable by congruence under `GL_4(k)` for any `μ₁₄ : k`. -/
theorem example43_not_congruenceDiag (k : Type*) [Field k] [NeZero (2 : k)] (μ₁₄ : k) :
    ¬ ∃ P : Matrix.GeneralLinearGroup (Fin 4) k,
      ∀ l : Fin 4, (congruentMatrices P (example43M k μ₁₄) l).IsDiag := by
  rintro ⟨P, hDiag⟩
  have hrank : ∀ a b : Fin 4,
      example43M k μ₁₄ 1 a b = if a = 3 ∧ b = 3 then 2 else 0 := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [example43M_apply]
  rcases exists_rankOne_null_vec hrank P hDiag with ⟨v, hv3, hnull⟩
  have hv3_zero : v 3 = 0 := by
    have h0 := hnull 0 1 (by decide)
    simp only [Fin.sum_univ_four, example43M_apply, zero_mul, zero_add, neg_one_mul,
      neg_eq_zero] at h0
    exact h0
  exact hv3 hv3_zero

/-- Over any field of characteristic not `2`, when `μ₁₄ ^ 2 = 1` and `sgn = 1 ∨ sgn = -1`,
`example43M k μ₁₄` fails the twisted exterior differential compatibility condition on
`QuantumAffineSpace (cliffordToQuantumParam (example43Mu k μ₁₄ sgn))`. -/
theorem example43_exteriorDiff_obstruction {k : Type*} [Field k] [NeZero (2 : k)]
    {μ₁₄ sgn : k} (hμ : μ₁₄ ^ 2 = 1) (hsgn : sgn = 1 ∨ sgn = -1) :
    let q := cliffordToQuantumParam (example43Mu k μ₁₄ sgn)
    ¬ (∀ i j : Fin 4, i < j →
      exteriorDiff q (TwistedExteriorAlgebra.ιForm q
        (∑ l : Fin 4, example43M k μ₁₄ l i j • (QuantumAffineSpace.gen l) ^ 2)) = 0) := by
  dsimp only
  have hμ0 : μ₁₄ ≠ 0 := by
    intro h0; rw [h0, zero_pow (by norm_num)] at hμ; exact zero_ne_one hμ
  have hskew := isSkewParamMatrix_example43Mu hμ hsgn
  intro h
  have hDiag : ∀ l : Fin 4, (example43M k μ₁₄ l).IsDiag :=
    (exteriorDiff_skewCliffordRel_eq_zero_iff_isDiag hskew
      (isMuSymmetric_example43M hμ0 sgn)).mp fun i j hij ↦ by
      rw [map_sub, map_sub, exteriorDiff_skewRel_eq_zero hskew (ne_of_lt hij), zero_sub,
        neg_eq_zero]
      exact h i j hij
  have h13 : example43M k μ₁₄ 0 1 3 = -1 := example43M_apply k μ₁₄ 0 1 3
  exact one_ne_zero (neg_eq_zero.mp (h13.symm.trans (hDiag 0 (by decide : (1 : Fin 4) ≠ 3))))

end Example43

/-! ### 4. Three-Generator Non-Smooth Example (`\label{ExampleNoDS}`, Fourth Example) -/

section Example44

/-- Printed defining relations on generators `x : Fin 3 → C` for the three-generator
Nafari–Vancliff example. -/
@[expose] def Example44PrintedRels (k : Type*) {C : Type*} [Field k] [Ring C] [Algebra k C]
    (x : Fin 3 → C) : Prop :=
  x 0 * x 1 + (2 : k) • (x 1 * x 0) = x 2 ^ 2 ∧
    x 0 * x 2 + x 2 * x 0 = 0 ∧
    x 1 * x 2 + x 2 * x 1 = 0

/-- Definitional unfolding of `Example44PrintedRels`. -/
theorem example44PrintedRels_def (k : Type*) {C : Type*} [Field k] [Ring C] [Algebra k C]
    (x : Fin 3 → C) :
    Example44PrintedRels k x =
      (x 0 * x 1 + (2 : k) • (x 1 * x 0) = x 2 ^ 2 ∧
        x 0 * x 2 + x 2 * x 0 = 0 ∧
        x 1 * x 2 + x 2 * x 1 = 0) := rfl

@[simp, grind =]
theorem example44PrintedRels_iff (k : Type*) {C : Type*} [Field k] [Ring C] [Algebra k C]
    (x : Fin 3 → C) :
    Example44PrintedRels k x ↔
      x 0 * x 1 + (2 : k) • (x 1 * x 0) = x 2 ^ 2 ∧
        x 0 * x 2 + x 2 * x 0 = 0 ∧
        x 1 * x 2 + x 2 * x 1 = 0 := Iff.rfl

/-- In characteristic not `2`, every graded skew Clifford algebra for
`(example44Mu k, example44M k)` satisfies `Example44PrintedRels k x` together with `y_l = x_l^2`
for `l = 0, 1, 2`. -/
theorem example44_printedRels_of_skewClifford {k C : Type*} [Field k] [NeZero (2 : k)]
    [Ring C] [Algebra k C] {𝒜 : ℤ → Submodule k C} [GradedAlgebra 𝒜]
    {x y : Fin 3 → C}
    (h : IsGradedSkewCliffordAlgebra k (example44Mu k) (example44M k) 𝒜 x y) :
    Example44PrintedRels k x ∧ y 0 = x 0 ^ 2 ∧ y 1 = x 1 ^ 2 ∧ y 2 = x 2 ^ 2 := by
  have h2 : (2 : k) ≠ 0 := NeZero.ne (2 : k)
  have hdiag : ∀ i : Fin 3, (2 : k) • x i ^ 2 = ∑ l : Fin 3, example44M k l i i • y l := by
    intro i
    have hrel := h.skew_rel i i
    rw [h.isSkewParam.diag_eq_one i, one_smul, ← sq, ← two_smul k] at hrel
    exact hrel
  have hd0 : (2 : k) • x 0 ^ 2 = (2 : k) • y 0 := by
    simpa only [Fin.sum_univ_three, example44M_apply, zero_smul, add_zero] using hdiag 0
  have hd1 : (2 : k) • x 1 ^ 2 = (2 : k) • y 1 := by
    simpa only [Fin.sum_univ_three, example44M_apply, zero_smul, zero_add, add_zero] using hdiag 1
  have hd2 : (2 : k) • x 2 ^ 2 = (2 : k) • y 2 := by
    simpa only [Fin.sum_univ_three, example44M_apply, zero_smul, zero_add] using hdiag 2
  have hy0 : y 0 = x 0 ^ 2 := smul_right_injective C h2 (by dsimp only; exact hd0.symm)
  have hy1 : y 1 = x 1 ^ 2 := smul_right_injective C h2 (by dsimp only; exact hd1.symm)
  have hy2 : y 2 = x 2 ^ 2 := smul_right_injective C h2 (by dsimp only; exact hd2.symm)
  have hr01 : x 0 * x 1 + (2 : k) • (x 1 * x 0) = y 2 := by
    have hrel := h.skew_rel 0 1
    simp only [Fin.sum_univ_three, example44Mu_apply, example44M_apply, zero_smul, one_smul,
      zero_add] at hrel
    exact hrel
  have hr02 : x 0 * x 2 + x 2 * x 0 = 0 := by
    have hrel := h.skew_rel 0 2
    simp only [Fin.sum_univ_three, example44Mu_apply, example44M_apply, one_smul, zero_smul,
      add_zero] at hrel
    exact hrel
  have hr12 : x 1 * x 2 + x 2 * x 1 = 0 := by
    have hrel := h.skew_rel 1 2
    simp only [Fin.sum_univ_three, example44Mu_apply, example44M_apply, one_smul, zero_smul,
      add_zero] at hrel
    exact hrel
  exact ⟨⟨hr01.trans hy2, hr02, hr12⟩, hy0, hy1, hy2⟩

/-- Non-vacuous `Nontrivial` witness over `ℚ` on `TrivSqZeroExt ℚ (Fin 3 → ℚ)` satisfying
`IsGradedSkewCliffordAlgebra`, `Example44PrintedRels`, and `LinearIndependent ℚ x`. -/
theorem example44_nonvacuous_rat :
    let C := TrivSqZeroExt ℚ (Fin 3 → ℚ)
    let x : Fin 3 → C := fun r ↦ TrivSqZeroExt.inr (Pi.single r (1 : ℚ))
    let y : Fin 3 → C := fun _ ↦ (0 : C)
    Nontrivial C ∧
      (∃ (𝒜 : ℤ → Submodule ℚ C) (_ : GradedAlgebra 𝒜),
        IsGradedSkewCliffordAlgebra ℚ (example44Mu ℚ) (example44M ℚ) 𝒜 x y) ∧
      Example44PrintedRels ℚ x ∧
      LinearIndependent ℚ x := by
  dsimp only
  have hGSCA := exists_grading_tsze_skewClifford
    (isSkewParamMatrix_example44Mu ℚ)
    (isMuSymmetric_example44M ℚ)
  have hrels : Example44PrintedRels ℚ
      (fun r : Fin 3 ↦
        (TrivSqZeroExt.inr (Pi.single r (1 : ℚ)) : TrivSqZeroExt ℚ (Fin 3 → ℚ))) := by
    simp [Example44PrintedRels, sq, TrivSqZeroExt.inr_mul_inr]
  exact ⟨inferInstance, hGSCA, hrels, tszeVec_linearIndependent 3⟩

/-- Over every field `k`, `example44M k` is never simultaneously diagonalizable by congruence under
`GL_3(k)`, because `example44M k 2` has `(0, 1)` entry `1` and `(1, 0)` entry `2⁻¹ ≠ 1`. -/
theorem example44_not_congruenceDiag (k : Type*) [Field k] :
    ¬ ∃ P : Matrix.GeneralLinearGroup (Fin 3) k,
      ∀ l : Fin 3, (congruentMatrices P (example44M k) l).IsDiag := by
  have hne : example44M k 2 0 1 ≠ example44M k 2 1 0 := by
    simp only [example44M_apply]
    intro heq
    by_cases h2 : (2 : k) = 0
    · rw [h2, inv_zero] at heq
      exact one_ne_zero heq
    · have hm := congrArg (2 * ·) heq
      simp only [mul_one, mul_inv_cancel₀ h2] at hm
      have h10 : (1 : k) = 0 := by linear_combination hm
      exact one_ne_zero h10
  exact not_congruenceDiag_of_not_isSymm hne

/-- Over any field of characteristic not `2`, `example44M k` fails the twisted exterior
differential compatibility condition on
`QuantumAffineSpace (cliffordToQuantumParam (example44Mu k))`. -/
theorem example44_exteriorDiff_obstruction (k : Type*) [Field k] [NeZero (2 : k)] :
    let q := cliffordToQuantumParam (example44Mu k)
    ¬ (∀ i j : Fin 3, i < j →
      exteriorDiff q (TwistedExteriorAlgebra.ιForm q
        (∑ l : Fin 3, example44M k l i j • (QuantumAffineSpace.gen l) ^ 2)) = 0) := by
  dsimp only
  have hskew := isSkewParamMatrix_example44Mu k
  intro h
  have hDiag : ∀ l : Fin 3, (example44M k l).IsDiag :=
    (exteriorDiff_skewCliffordRel_eq_zero_iff_isDiag hskew
      (isMuSymmetric_example44M k)).mp fun i j hij ↦ by
      rw [map_sub, map_sub, exteriorDiff_skewRel_eq_zero hskew (ne_of_lt hij), zero_sub,
        neg_eq_zero]
      exact h i j hij
  have h01 : example44M k 2 0 1 = 1 := example44M_apply k 2 0 1
  exact one_ne_zero (h01.symm.trans (hDiag 2 (by decide : (0 : Fin 3) ≠ 1)))

end Example44

end Papers.arxiv_2511_15113
