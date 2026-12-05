module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizaveta Streltsova, Uli Wagner, "Linear
   relations between face numbers of levels in arrangements", arXiv:2504.07752v1,
   https://arxiv.org/abs/2504.07752v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.CovectorComplex.Realization
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.LinearAlgebra.LinearIndependent.GeneralPosition

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases

/-!
# Vector Configurations, Dissection/Dependency Patterns, and $f$-Matrices

Foundational definitions and invariance properties for Streltsova–Wagner (`arXiv:2504.07752v1`):
vector configurations $V : \mathrm{Fin}\, n \to \mathrm{Fin}\, r \to \mathbb{R}$ in general
position (`TauCeti.InGeneralPosition`), pointed configurations, polar-dual dissection patterns
$\mathcal{F}(V)$ (connected to `CovectorComplex.linearCovectors`), linear dependency patterns
$\mathcal{F}^*(V)$, $f$-matrices and $f^*$-matrices, bivariate $f$- and $f^*$-polynomials,
homogeneous lifts $p, p^*$, and antipodal symmetry.

## Main declarations

- `configMatrix`, `linearIndependent_of_inGeneralPosition`, `rank_configMatrix`: column matrix
  view of a configuration, subset independence, and full row rank.
- `IsPointed`, `pointLift`, `isPointed_pointLift`: pointedness and affine point-set lifts.
- `dissectionPatterns`, `dissectionFinset`, `mem_dissectionPatterns_iff_linearCovectors`:
  $\mathcal{F}(V)$ and its relation to `CovectorComplex.linearCovectors`.
- `dependencyPatterns`, `dependencyFinset`: $\mathcal{F}^*(V)$ via nontrivial linear dependencies.
- `dissectionPatterns_mulVec`, `dependencyPatterns_mulVec`,
  `dissectionPatterns_smul_pos`, `dependencyPatterns_smul_pos`: `GL_r(ℝ)` and positive
  rescaling invariance.
- `zeroCount`, `negCount`, `posCount`, `fCount`, `fMat`, `fMatReal`, `fPoly`, `pPoly`,
  `fStarCount`, `fStarMat`, `fStarMatReal`, `fStarPoly`, `pStarPoly`: counting functions and
  polynomial encodings (`def:f-poly`, `def:fstar-poly`).
- `fCount_antipodal`, `pPoly_antipodal`, `fPoly_antipodal_posCount`, `fPoly_eval_antipodal`:
  antipodal symmetry (`obs:f-antipodal-symm`).

## Source correspondence

Compiled source `socg25-DS_arxiv.tex` (`arXiv:2504.07752v1`):

- Section 1.1 (`sec:arrangments`): `configMatrix`, `dissectionPatterns`, `IsPointed`,
  `def:f-poly` (`fCount`, `fMat`, `fPoly`), `obs:f-antipodal-symm` (`fCount_antipodal`,
  `pPoly_antipodal`, `fPoly_eval_antipodal`).
- Section 1.2: `dependencyPatterns`, invariance under invertible linear maps and positive scaling,
  `def:fstar-poly` (`fStarCount`, `fStarMat`, `fStarPoly`).

## Formalization notes

None.
-/

public section

open scoped BigOperators Matrix
open PaperLib

namespace Papers.arxiv_2504_07752

/-! ### 1. Configurations, Column Matrices, and General Position -/

section ConfigBasics

/-- Column matrix `(Matrix.of V)ᵀ : Matrix (Fin r) (Fin n) ℝ` whose `i`-th column is `V i`. -/
def configMatrix {n r : ℕ} (V : Fin n → Fin r → ℝ) : Matrix (Fin r) (Fin n) ℝ :=
  (Matrix.of V)ᵀ

lemma configMatrix_def {n r : ℕ} (V : Fin n → Fin r → ℝ) :
    configMatrix V = (Matrix.of V)ᵀ := by rfl

@[simp, grind =]
lemma configMatrix_apply {n r : ℕ} (V : Fin n → Fin r → ℝ) (j : Fin r) (i : Fin n) :
    configMatrix V j i = V i j := by rfl

@[simp]
lemma configMatrix_col {n r : ℕ} (V : Fin n → Fin r → ℝ) (i : Fin n) :
    (configMatrix V).col i = V i := by rfl

/-- Any subset of at most `r` vectors from an `n`-vector configuration in general position
(`r ≤ n`) is linearly independent. -/
lemma linearIndependent_of_inGeneralPosition {n r : ℕ} {V : Fin n → Fin r → ℝ}
    (hrn : r ≤ n) (hV : TauCeti.InGeneralPosition V) {s : Finset (Fin n)} (hs : s.card ≤ r) :
    LinearIndependent ℝ (fun i : s ↦ V i.1) := by
  classical
  obtain ⟨t, hst, ht⟩ := Finset.exists_superset_card_eq hs (by simpa using hrn)
  have ht_li : LinearIndependent ℝ (fun i : t ↦ V i.1) := hV.linearIndependent t ht
  let f : s → t := fun i ↦ ⟨i.1, hst i.2⟩
  have hf : Function.Injective f := fun a b h ↦ Subtype.ext (congrArg (fun x : t ↦ x.1) h)
  exact ht_li.comp f hf

/-- Every vector in a configuration in general position (`1 ≤ r ≤ n`) is nonzero. -/
lemma vector_ne_zero_of_inGeneralPosition {n r : ℕ} {V : Fin n → Fin r → ℝ}
    (hr : 1 ≤ r) (hrn : r ≤ n) (hV : TauCeti.InGeneralPosition V) (i : Fin n) :
    V i ≠ 0 := by
  have hli := linearIndependent_of_inGeneralPosition hrn hV
    (s := {i}) (by simpa using hr)
  exact hli.ne_zero ⟨i, Finset.mem_singleton_self i⟩

/-- A configuration of `n ≥ r` vectors in general position in `ℝ^r` has full row rank `r`. -/
lemma rank_configMatrix {n r : ℕ} {V : Fin n → Fin r → ℝ}
    (hrn : r ≤ n) (hV : TauCeti.InGeneralPosition V) :
    (configMatrix V).rank = r := by
  classical
  obtain ⟨t, _, ht⟩ := Finset.exists_superset_card_eq (s := (∅ : Finset (Fin n)))
    (Nat.zero_le r) (by simpa using hrn)
  let eqv : Fin r ≃ t := (Fintype.equivFinOfCardEq (by simpa using ht)).symm
  let e : Fin r → Fin n := fun j ↦ (eqv j).1
  have he_inj : Function.Injective e := fun a b h ↦ eqv.injective (Subtype.ext h)
  have hdet_row : (Matrix.of fun j k ↦ V (e j) k).det ≠ 0 :=
    (TauCeti.inGeneralPosition_iff_det_ne_zero.mp hV) e he_inj
  have hdet : ((configMatrix V).submatrix id e).det ≠ 0 := by
    have htr : ((configMatrix V).submatrix id e)ᵀ = Matrix.of fun j k ↦ V (e j) k := by
      ext j k; rfl
    rw [← Matrix.det_transpose, htr]
    exact hdet_row
  have hge : r ≤ (configMatrix V).rank := by
    simpa using (Matrix.rank_of_det_ne_zero hdet).symm.trans_le
      (Matrix.rank_submatrix_le (configMatrix V) id e)
  exact le_antisymm (Matrix.rank_le_height (configMatrix V)) hge

/-- In general position (`r ≤ n`), `u ⬝ᵥ V i = 0` for all `i` forces `u = 0`. -/
lemma eq_zero_of_forall_dotProduct_eq_zero {n r : ℕ} {V : Fin n → Fin r → ℝ}
    (hrn : r ≤ n) (hV : TauCeti.InGeneralPosition V) {u : Fin r → ℝ}
    (hu : ∀ i : Fin n, u ⬝ᵥ V i = 0) : u = 0 := by
  classical
  obtain ⟨t, _, ht⟩ := Finset.exists_superset_card_eq (s := (∅ : Finset (Fin n)))
    (Nat.zero_le r) (by simpa using hrn)
  let eqv : Fin r ≃ t := (Fintype.equivFinOfCardEq (by simpa using ht)).symm
  let e : Fin r → Fin n := fun j ↦ (eqv j).1
  have he_inj : Function.Injective e := fun a b h ↦ eqv.injective (Subtype.ext h)
  let M : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun j k ↦ V (e j) k
  have hMdet : M.det ≠ 0 := (TauCeti.inGeneralPosition_iff_det_ne_zero.mp hV) e he_inj
  have hMu : M *ᵥ u = 0 := by
    ext j
    have hj := hu (e j)
    rw [dotProduct_comm] at hj
    exact hj
  exact Matrix.eq_zero_of_mulVec_eq_zero hMdet hMu

/-- Left multiplication of `configMatrix V` by `A` corresponds column-wise to `A *ᵥ V i`. -/
lemma configMatrix_mulVec {n r m : ℕ} (A : Matrix (Fin m) (Fin r) ℝ)
    (V : Fin n → Fin r → ℝ) :
    configMatrix (fun i ↦ A *ᵥ V i) = A * configMatrix V := by
  ext j i
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- For an invertible matrix `A`, `fun i ↦ A *ᵥ V i` preserves `TauCeti.InGeneralPosition`. -/
lemma inGeneralPosition_mulVec {n r : ℕ} {V : Fin n → Fin r → ℝ}
    (hV : TauCeti.InGeneralPosition V) (A : Matrix (Fin r) (Fin r) ℝ) (hA : A.det ≠ 0) :
    TauCeti.InGeneralPosition (fun i ↦ A *ᵥ V i) := by
  have hAt : Aᵀ.det ≠ 0 := by simpa [Matrix.det_transpose] using hA
  simpa [Matrix.transpose_transpose] using hV.comp_matrix Aᵀ hAt

end ConfigBasics

/-! ### 2. Pointed Configurations and Affine Point Lifts -/

section Pointed

/-- A vector configuration `V : Fin n → Fin r → ℝ` is **pointed** if all its vectors lie in some
open linear halfspace `{x | 0 < u ⬝ᵥ x}`. -/
def IsPointed {n r : ℕ} (V : Fin n → Fin r → ℝ) : Prop :=
  ∃ u : Fin r → ℝ, ∀ i : Fin n, 0 < u ⬝ᵥ V i

lemma isPointed_def {n r : ℕ} (V : Fin n → Fin r → ℝ) :
    IsPointed V ↔ ∃ u : Fin r → ℝ, ∀ i : Fin n, 0 < u ⬝ᵥ V i := by rfl

/-- Lift of a point configuration `p : Fin n → Fin d → ℝ` in `ℝ^d` to vectors `(1, p i)` in
`ℝ^(d + 1)`. -/
def pointLift {n d : ℕ} (p : Fin n → Fin d → ℝ) : Fin n → Fin (d + 1) → ℝ :=
  fun i ↦ Fin.cons 1 (p i)

lemma pointLift_def {n d : ℕ} (p : Fin n → Fin d → ℝ) :
    pointLift p = fun i ↦ Fin.cons 1 (p i) := by rfl

@[simp, grind =]
lemma pointLift_zero {n d : ℕ} (p : Fin n → Fin d → ℝ) (i : Fin n) :
    pointLift p i 0 = 1 := by rfl

@[simp, grind =]
lemma pointLift_succ {n d : ℕ} (p : Fin n → Fin d → ℝ) (i : Fin n) (j : Fin d) :
    pointLift p i j.succ = p i j := by rfl

/-- The lift `pointLift p` is always pointed (witnessed by the first coordinate vector). -/
lemma isPointed_pointLift {n d : ℕ} (p : Fin n → Fin d → ℝ) : IsPointed (pointLift p) := by
  refine ⟨Fin.cons 1 0, fun i ↦ ?_⟩
  rw [pointLift_def, dotProduct, Fin.sum_univ_succ]
  simp

end Pointed

/-! ### 3. Dissection Patterns $\mathcal{F}(V)$ and Dependency Patterns $\mathcal{F}^*(V)$ -/

section Patterns

/-- Set of **dissection patterns** (polar-dual arrangement face signatures) $\mathcal{F}(V)$:
sign vectors `(SignType.sign (u ⬝ᵥ V i))_i` as `u` ranges over nonzero vectors in `ℝ^r`. -/
def dissectionPatterns {n r : ℕ} (V : Fin n → Fin r → ℝ) : Set (Fin n → SignType) :=
  {F | ∃ u : Fin r → ℝ, u ≠ 0 ∧ ∀ i : Fin n, F i = SignType.sign (u ⬝ᵥ V i)}

lemma dissectionPatterns_def {n r : ℕ} (V : Fin n → Fin r → ℝ) :
    dissectionPatterns V =
      {F | ∃ u : Fin r → ℝ, u ≠ 0 ∧ ∀ i : Fin n, F i = SignType.sign (u ⬝ᵥ V i)} := by rfl

@[simp, grind =]
lemma mem_dissectionPatterns_iff {n r : ℕ} (V : Fin n → Fin r → ℝ) (F : Fin n → SignType) :
    F ∈ dissectionPatterns V ↔
      ∃ u : Fin r → ℝ, u ≠ 0 ∧ ∀ i : Fin n, F i = SignType.sign (u ⬝ᵥ V i) := by rfl

/-- Bridge to `CovectorComplex.linearCovectors`: when `r ≤ n` and `V` is in general position,
$\mathcal{F}(V)$ is precisely the set of nonzero elements of `CovectorComplex.linearCovectors V`. -/
theorem mem_dissectionPatterns_iff_linearCovectors {n r : ℕ} {V : Fin n → Fin r → ℝ}
    (hrn : r ≤ n) (hV : TauCeti.InGeneralPosition V) (F : Fin n → SignType) :
    F ∈ dissectionPatterns V ↔ F ∈ CovectorComplex.linearCovectors V ∧ F ≠ 0 := by
  constructor
  · rintro ⟨u, hu, hF⟩
    let φ : (Fin r → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ u ⬝ᵥ x
        map_add' := fun x y ↦ dotProduct_add u x y
        map_smul' := fun c x ↦ by simp [dotProduct_smul] }
    refine ⟨⟨φ, fun i ↦ hF i⟩, ?_⟩
    intro hzero
    apply hu
    refine eq_zero_of_forall_dotProduct_eq_zero hrn hV fun i ↦ ?_
    have hi : SignType.sign (u ⬝ᵥ V i) = 0 := by
      simpa [hzero] using (hF i).symm
    exact sign_eq_zero_iff.mp hi
  · rintro ⟨⟨φ, hφ⟩, hFne⟩
    let u : Fin r → ℝ := fun j ↦ φ (Pi.single j 1)
    have hdot : ∀ x : Fin r → ℝ, φ x = u ⬝ᵥ x := fun x ↦ by
      have hx : x = ∑ j : Fin r, x j • Pi.single j (1 : ℝ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx, map_sum]
      simp only [map_smul, smul_eq_mul, dotProduct, u]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have hu : u ≠ 0 := by
      intro h0
      apply hFne
      ext i
      rw [hφ i, hdot (V i), h0, zero_dotProduct, sign_zero, Pi.zero_apply]
    exact ⟨u, hu, fun i ↦ by simpa [hdot (V i)] using hφ i⟩

private lemma sign_neg_real (x : ℝ) : SignType.sign (-x) = -SignType.sign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [sign_neg hx, sign_pos (neg_pos.mpr hx)]; rfl
  · simp
  · rw [sign_pos hx, sign_neg (neg_lt_zero.mpr hx)]

/-- Negation symmetry on `dissectionPatterns V`: `F ∈ ℱ(V)` iff `-F ∈ ℱ(V)`. -/
lemma neg_mem_dissectionPatterns_iff {n r : ℕ} (V : Fin n → Fin r → ℝ) (F : Fin n → SignType) :
    -F ∈ dissectionPatterns V ↔ F ∈ dissectionPatterns V := by
  suffices h : ∀ G, G ∈ dissectionPatterns V → -G ∈ dissectionPatterns V from
    ⟨fun hg ↦ by simpa using h (-F) hg, h F⟩
  rintro G ⟨u, hu, hG⟩
  refine ⟨-u, neg_ne_zero.mpr hu, fun i ↦ ?_⟩
  rw [Pi.neg_apply, hG i, neg_dotProduct, sign_neg_real]

/-- Set of **dependency patterns** $\mathcal{F}^*(V)$: sign vectors `(SignType.sign (c i))_i` of
nontrivial linear dependencies `∑ i, c i • V i = 0`. -/
def dependencyPatterns {n r : ℕ} (V : Fin n → Fin r → ℝ) : Set (Fin n → SignType) :=
  {F | ∃ c : Fin n → ℝ, c ≠ 0 ∧ (∑ i : Fin n, c i • V i = 0) ∧
    ∀ i : Fin n, F i = SignType.sign (c i)}

lemma dependencyPatterns_def {n r : ℕ} (V : Fin n → Fin r → ℝ) :
    dependencyPatterns V =
      {F | ∃ c : Fin n → ℝ, c ≠ 0 ∧ (∑ i : Fin n, c i • V i = 0) ∧
        ∀ i : Fin n, F i = SignType.sign (c i)} := by rfl

@[simp, grind =]
lemma mem_dependencyPatterns_iff {n r : ℕ} (V : Fin n → Fin r → ℝ) (F : Fin n → SignType) :
    F ∈ dependencyPatterns V ↔
      ∃ c : Fin n → ℝ, c ≠ 0 ∧ (∑ i : Fin n, c i • V i = 0) ∧
        ∀ i : Fin n, F i = SignType.sign (c i) := by rfl

/-- Kernel characterization: `∑ i, c i • V i = 0` iff `configMatrix V *ᵥ c = 0`. -/
lemma sum_smul_eq_zero_iff_configMatrix_mulVec {n r : ℕ} (V : Fin n → Fin r → ℝ) (c : Fin n → ℝ) :
    (∑ i : Fin n, c i • V i = 0) ↔ configMatrix V *ᵥ c = 0 := by
  rw [funext_iff, funext_iff]
  refine forall_congr' fun j ↦ ?_
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, smul_eq_mul, mul_comm]

/-- Negation symmetry on `dependencyPatterns V`: `F ∈ ℱ^*(V)` iff `-F ∈ ℱ^*(V)`. -/
lemma neg_mem_dependencyPatterns_iff {n r : ℕ} (V : Fin n → Fin r → ℝ) (F : Fin n → SignType) :
    -F ∈ dependencyPatterns V ↔ F ∈ dependencyPatterns V := by
  suffices h : ∀ G, G ∈ dependencyPatterns V → -G ∈ dependencyPatterns V from
    ⟨fun hg ↦ by simpa using h (-F) hg, h F⟩
  rintro G ⟨c, hc0, hsum, hG⟩
  refine ⟨-c, neg_ne_zero.mpr hc0, by simp [neg_smul, Finset.sum_neg_distrib, hsum], fun i ↦ ?_⟩
  rw [Pi.neg_apply, Pi.neg_apply, hG i, sign_neg_real]

/-- Finite set of all dissection patterns of `V`. -/
noncomputable def dissectionFinset {n r : ℕ} (V : Fin n → Fin r → ℝ) :
    Finset (Fin n → SignType) := by
  classical
  exact Finset.univ.filter (fun F ↦ F ∈ dissectionPatterns V)

@[simp]
lemma mem_dissectionFinset_iff {n r : ℕ} (V : Fin n → Fin r → ℝ) (F : Fin n → SignType) :
    F ∈ dissectionFinset V ↔ F ∈ dissectionPatterns V := by
  classical
  simp [dissectionFinset]

/-- Finite set of all dependency patterns of `V`. -/
noncomputable def dependencyFinset {n r : ℕ} (V : Fin n → Fin r → ℝ) :
    Finset (Fin n → SignType) := by
  classical
  exact Finset.univ.filter (fun F ↦ F ∈ dependencyPatterns V)

@[simp]
lemma mem_dependencyFinset_iff {n r : ℕ} (V : Fin n → Fin r → ℝ) (F : Fin n → SignType) :
    F ∈ dependencyFinset V ↔ F ∈ dependencyPatterns V := by
  classical
  simp [dependencyFinset]

end Patterns

/-! ### 4. Invariance under `GL_r(ℝ)` and Positive Rescaling -/

section Invariance

/-- `dissectionPatterns` is invariant under invertible linear transformations of `ℝ^r`. -/
theorem dissectionPatterns_mulVec {n r : ℕ} (V : Fin n → Fin r → ℝ)
    (A : Matrix (Fin r) (Fin r) ℝ) (hA : A.det ≠ 0) :
    dissectionPatterns (fun i ↦ A *ᵥ V i) = dissectionPatterns V := by
  ext F
  simp only [mem_dissectionPatterns_iff]
  constructor
  · rintro ⟨u, hu, hF⟩
    refine ⟨Aᵀ *ᵥ u, fun h ↦ hu (Matrix.eq_zero_of_mulVec_eq_zero
      (by simpa [Matrix.det_transpose] using hA) h), fun i ↦ ?_⟩
    have hi := hF i
    rwa [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose] at hi
  · rintro ⟨u, hu, hF⟩
    refine ⟨(Aᵀ)⁻¹ *ᵥ u, fun h ↦ hu ?_, fun i ↦ ?_⟩
    · have hAt : IsUnit Aᵀ.det := isUnit_iff_ne_zero.mpr (by simpa [Matrix.det_transpose] using hA)
      have hmul := congrArg (Aᵀ *ᵥ ·) h
      simpa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hAt] using hmul
    · have hAt : IsUnit Aᵀ.det := isUnit_iff_ne_zero.mpr (by simpa [Matrix.det_transpose] using hA)
      have heq : ((Aᵀ)⁻¹ *ᵥ u) ⬝ᵥ (A *ᵥ V i) = u ⬝ᵥ V i := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv _ hAt, Matrix.one_mulVec]
      simpa [heq] using hF i

/-- `dependencyPatterns` is invariant under invertible linear transformations of `ℝ^r`. -/
theorem dependencyPatterns_mulVec {n r : ℕ} (V : Fin n → Fin r → ℝ)
    (A : Matrix (Fin r) (Fin r) ℝ) (hA : A.det ≠ 0) :
    dependencyPatterns (fun i ↦ A *ᵥ V i) = dependencyPatterns V := by
  ext F
  simp only [mem_dependencyPatterns_iff]
  have hsum_eq : ∀ c : Fin n → ℝ,
      (∑ i : Fin n, c i • (A *ᵥ V i)) = A *ᵥ (∑ i : Fin n, c i • V i) := fun c ↦ by
    simp [Matrix.mulVec_sum, Matrix.mulVec_smul]
  constructor
  · rintro ⟨c, hc0, hsum, hF⟩
    rw [hsum_eq] at hsum
    exact ⟨c, hc0, Matrix.eq_zero_of_mulVec_eq_zero hA hsum, hF⟩
  · rintro ⟨c, hc0, hsum, hF⟩
    exact ⟨c, hc0, by rw [hsum_eq, hsum, Matrix.mulVec_zero], hF⟩

/-- `dissectionPatterns` is invariant under positive column rescaling. -/
theorem dissectionPatterns_smul_pos {n r : ℕ} (V : Fin n → Fin r → ℝ)
    (α : Fin n → ℝ) (hα : ∀ i, 0 < α i) :
    dissectionPatterns (fun i ↦ α i • V i) = dissectionPatterns V := by
  ext F
  simp only [mem_dissectionPatterns_iff]
  constructor <;> rintro ⟨u, hu, hF⟩ <;> refine ⟨u, hu, fun i ↦ ?_⟩
  · have hi := hF i
    rwa [dotProduct_smul, smul_eq_mul, sign_mul, sign_pos (hα i), one_mul] at hi
  · rw [dotProduct_smul, smul_eq_mul, sign_mul, sign_pos (hα i), one_mul]
    exact hF i

/-- `dependencyPatterns` is invariant under positive column rescaling. -/
theorem dependencyPatterns_smul_pos {n r : ℕ} (V : Fin n → Fin r → ℝ)
    (α : Fin n → ℝ) (hα : ∀ i, 0 < α i) :
    dependencyPatterns (fun i ↦ α i • V i) = dependencyPatterns V := by
  ext F
  simp only [mem_dependencyPatterns_iff]
  constructor
  · rintro ⟨c, hc0, hsum, hF⟩
    refine ⟨fun i ↦ c i * α i, fun h ↦ hc0 (funext fun i ↦ ?_), ?_, fun i ↦ ?_⟩
    · have hi := congrFun h i
      exact (mul_eq_zero.mp hi).resolve_right (ne_of_gt (hα i))
    · simpa [smul_smul, mul_assoc] using hsum
    · dsimp only
      rw [sign_mul, sign_pos (hα i), mul_one]
      exact hF i
  · rintro ⟨c, hc0, hsum, hF⟩
    refine ⟨fun i ↦ c i / α i, fun h ↦ hc0 (funext fun i ↦ ?_), ?_, fun i ↦ ?_⟩
    · have hi := congrFun h i
      exact (div_eq_zero_iff.mp hi).resolve_right (ne_of_gt (hα i))
    · convert hsum using 2 with i
      rw [smul_smul, div_mul_cancel₀ _ (ne_of_gt (hα i))]
    · dsimp only
      rw [div_eq_mul_inv, sign_mul, sign_pos (inv_pos.mpr (hα i)), mul_one]
      exact hF i

end Invariance

/-! ### 5. Sign Counts, $f$-Matrices, $f^*$-Matrices, and Polynomials -/

section FacePolynomials

/-- Number of zero coordinates `|F_0|` of a sign vector `F : Fin n → SignType`. -/
def zeroCount {n : ℕ} (F : Fin n → SignType) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ F i = 0).card

lemma zeroCount_def {n : ℕ} (F : Fin n → SignType) :
    zeroCount F = (Finset.univ.filter fun i : Fin n ↦ F i = 0).card := by rfl

/-- Number of negative coordinates `|F_-|` of a sign vector `F : Fin n → SignType`. -/
def negCount {n : ℕ} (F : Fin n → SignType) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ F i = -1).card

lemma negCount_def {n : ℕ} (F : Fin n → SignType) :
    negCount F = (Finset.univ.filter fun i : Fin n ↦ F i = -1).card := by rfl

/-- Number of positive coordinates `|F_+|` of a sign vector `F : Fin n → SignType`. -/
def posCount {n : ℕ} (F : Fin n → SignType) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ F i = 1).card

lemma posCount_def {n : ℕ} (F : Fin n → SignType) :
    posCount F = (Finset.univ.filter fun i : Fin n ↦ F i = 1).card := by rfl

@[simp]
lemma zeroCount_neg {n : ℕ} (F : Fin n → SignType) : zeroCount (-F) = zeroCount F := by
  simp [zeroCount]

@[simp]
lemma negCount_neg {n : ℕ} (F : Fin n → SignType) : negCount (-F) = posCount F := by
  simp only [negCount, posCount, Pi.neg_apply]
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  generalize F i = s; cases s <;> decide

@[simp]
lemma posCount_neg {n : ℕ} (F : Fin n → SignType) : posCount (-F) = negCount F := by
  simpa using (negCount_neg (-F)).symm

lemma zeroCount_add_negCount_add_posCount {n : ℕ} (F : Fin n → SignType) :
    zeroCount F + negCount F + posCount F = n := by
  rw [zeroCount_def, negCount_def, posCount_def]
  have h1 : Disjoint (Finset.univ.filter fun i : Fin n ↦ F i = 0)
      (Finset.univ.filter fun i : Fin n ↦ F i = -1) := by
    rw [Finset.disjoint_filter]
    intro i _ h0 h1; rw [h0] at h1; revert h1; decide
  have h2 : Disjoint ((Finset.univ.filter fun i : Fin n ↦ F i = 0) ∪
        (Finset.univ.filter fun i : Fin n ↦ F i = -1))
      (Finset.univ.filter fun i : Fin n ↦ F i = 1) := by
    rw [Finset.disjoint_left]
    intro i hi hpos
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hi hpos
    rcases hi with h0 | hneg <;> [rw [h0] at hpos; rw [hneg] at hpos] <;> revert hpos <;> decide
  have hu : (Finset.univ.filter fun i : Fin n ↦ F i = 0) ∪
      (Finset.univ.filter fun i : Fin n ↦ F i = -1) ∪
      (Finset.univ.filter fun i : Fin n ↦ F i = 1) = (Finset.univ : Finset (Fin n)) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    generalize F i = s; cases s <;> decide
  calc (Finset.univ.filter fun i : Fin n ↦ F i = 0).card +
        (Finset.univ.filter fun i : Fin n ↦ F i = -1).card +
        (Finset.univ.filter fun i : Fin n ↦ F i = 1).card
      = ((Finset.univ.filter fun i : Fin n ↦ F i = 0) ∪
          (Finset.univ.filter fun i : Fin n ↦ F i = -1)).card +
          (Finset.univ.filter fun i : Fin n ↦ F i = 1).card := by
        rw [Finset.card_union_of_disjoint h1]
    _ = (Finset.univ : Finset (Fin n)).card := by
        rw [← Finset.card_union_of_disjoint h2, hu]
    _ = n := Finset.card_fin n

lemma zeroCount_le {n : ℕ} (F : Fin n → SignType) : zeroCount F ≤ n := by
  have := zeroCount_add_negCount_add_posCount F; omega

lemma negCount_le {n : ℕ} (F : Fin n → SignType) : negCount F ≤ n := by
  have := zeroCount_add_negCount_add_posCount F; omega

lemma posCount_le {n : ℕ} (F : Fin n → SignType) : posCount F ≤ n := by
  have := zeroCount_add_negCount_add_posCount F; omega

/-- Face number `f_{s,t}(V)`: number of dissection patterns `F ∈ ℱ(V)` with `|F_0| = s` and
`|F_-| = t`. -/
noncomputable def fCount {n r : ℕ} (V : Fin n → Fin r → ℝ) (s t : ℕ) : ℕ :=
  ((dissectionFinset V).filter fun F ↦ zeroCount F = s ∧ negCount F = t).card

lemma fCount_def {n r : ℕ} (V : Fin n → Fin r → ℝ) (s t : ℕ) :
    fCount V s t = ((dissectionFinset V).filter fun F ↦ zeroCount F = s ∧ negCount F = t).card := by
  rfl

/-- Integer `f`-matrix `f(V) : Matrix (Fin r) (Fin (n + 1)) ℤ` with entry `(s, t) ↦ f_{s,t}(V)`.
-/
noncomputable def fMat {n r : ℕ} (V : Fin n → Fin r → ℝ) : Matrix (Fin r) (Fin (n + 1)) ℤ :=
  Matrix.of fun s t ↦ (fCount V s.1 t.1 : ℤ)

@[simp]
lemma fMat_apply {n r : ℕ} (V : Fin n → Fin r → ℝ) (s : Fin r) (t : Fin (n + 1)) :
    fMat V s t = (fCount V s.1 t.1 : ℤ) := by rfl

/-- Real `f`-matrix `f(V) : Matrix (Fin r) (Fin (n + 1)) ℝ`. -/
noncomputable def fMatReal {n r : ℕ} (V : Fin n → Fin r → ℝ) : Matrix (Fin r) (Fin (n + 1)) ℝ :=
  Matrix.of fun s t ↦ (fCount V s.1 t.1 : ℝ)

@[simp]
lemma fMatReal_apply {n r : ℕ} (V : Fin n → Fin r → ℝ) (s : Fin r) (t : Fin (n + 1)) :
    fMatReal V s t = (fCount V s.1 t.1 : ℝ) := by rfl

/-- Bivariate `f`-polynomial `f_V(x, y) = ∑_{F ∈ ℱ(V)} x^{|F_0|} y^{|F_-|}` in
`MvPolynomial (Fin 2) ℤ` (where `X 0` is `x` and `X 1` is `y`). -/
noncomputable def fPoly {n r : ℕ} (V : Fin n → Fin r → ℝ) : MvPolynomial (Fin 2) ℤ :=
  ∑ F ∈ dissectionFinset V, MvPolynomial.X 0 ^ zeroCount F * MvPolynomial.X 1 ^ negCount F

lemma fPoly_def {n r : ℕ} (V : Fin n → Fin r → ℝ) :
    fPoly V =
      ∑ F ∈ dissectionFinset V, MvPolynomial.X 0 ^ zeroCount F * MvPolynomial.X 1 ^ negCount F := by
  rfl

/-- Trivariate homogeneous `p`-polynomial `p(x, y, z) = ∑_{F ∈ ℱ(V)} x^{|F_+|} y^{|F_-|} z^{|F_0|}`
in `MvPolynomial (Fin 3) ℤ` (`X 0 = x`, `X 1 = y`, `X 2 = z`). -/
noncomputable def pPoly {n r : ℕ} (V : Fin n → Fin r → ℝ) : MvPolynomial (Fin 3) ℤ :=
  ∑ F ∈ dissectionFinset V,
    MvPolynomial.X 0 ^ posCount F * MvPolynomial.X 1 ^ negCount F * MvPolynomial.X 2 ^ zeroCount F

lemma pPoly_def {n r : ℕ} (V : Fin n → Fin r → ℝ) :
    pPoly V = ∑ F ∈ dissectionFinset V,
      MvPolynomial.X 0 ^ posCount F * MvPolynomial.X 1 ^ negCount F *
        MvPolynomial.X 2 ^ zeroCount F := by
  rfl

/-- Dependency-pattern count `f^*_{s,t}(V)`: number of `F ∈ ℱ^*(V)` with `|F_-| = t` and
`|F_+| = s - t` (equivalently `|F_+| + |F_-| = s` and `|F_-| = t`, `s ≤ n`). -/
noncomputable def fStarCount {n r : ℕ} (V : Fin n → Fin r → ℝ) (s t : ℕ) : ℕ :=
  ((dependencyFinset V).filter fun F ↦ posCount F + negCount F = s ∧ negCount F = t).card

lemma fStarCount_def {n r : ℕ} (V : Fin n → Fin r → ℝ) (s t : ℕ) :
    fStarCount V s t =
      ((dependencyFinset V).filter fun F ↦ posCount F + negCount F = s ∧ negCount F = t).card := by
  rfl

/-- Integer `f^*`-matrix `f^*(V) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ`. -/
noncomputable def fStarMat {n r : ℕ} (V : Fin n → Fin r → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Matrix.of fun s t ↦ (fStarCount V s.1 t.1 : ℤ)

@[simp]
lemma fStarMat_apply {n r : ℕ} (V : Fin n → Fin r → ℝ) (s t : Fin (n + 1)) :
    fStarMat V s t = (fStarCount V s.1 t.1 : ℤ) := by rfl

/-- Real `f^*`-matrix `f^*(V) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ`. -/
noncomputable def fStarMatReal {n r : ℕ} (V : Fin n → Fin r → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun s t ↦ (fStarCount V s.1 t.1 : ℝ)

@[simp]
lemma fStarMatReal_apply {n r : ℕ} (V : Fin n → Fin r → ℝ) (s t : Fin (n + 1)) :
    fStarMatReal V s t = (fStarCount V s.1 t.1 : ℝ) := by rfl

/-- Bivariate `f^*`-polynomial `f^*_V(x, y) = ∑_{F ∈ ℱ^*(V)} x^{|F_0|} y^{|F_-|}` in
`MvPolynomial (Fin 2) ℤ`. -/
noncomputable def fStarPoly {n r : ℕ} (V : Fin n → Fin r → ℝ) : MvPolynomial (Fin 2) ℤ :=
  ∑ F ∈ dependencyFinset V, MvPolynomial.X 0 ^ zeroCount F * MvPolynomial.X 1 ^ negCount F

lemma fStarPoly_def {n r : ℕ} (V : Fin n → Fin r → ℝ) :
    fStarPoly V =
      ∑ F ∈ dependencyFinset V, MvPolynomial.X 0 ^ zeroCount F * MvPolynomial.X 1 ^ negCount F := by
  rfl

/-- Trivariate homogeneous `p^*`-polynomial
`p^*(x, y, z) = ∑_{F ∈ ℱ^*(V)} x^{|F_+|} y^{|F_-|} z^{|F_0|}` in `MvPolynomial (Fin 3) ℤ`. -/
noncomputable def pStarPoly {n r : ℕ} (V : Fin n → Fin r → ℝ) : MvPolynomial (Fin 3) ℤ :=
  ∑ F ∈ dependencyFinset V,
    MvPolynomial.X 0 ^ posCount F * MvPolynomial.X 1 ^ negCount F * MvPolynomial.X 2 ^ zeroCount F

lemma pStarPoly_def {n r : ℕ} (V : Fin n → Fin r → ℝ) :
    pStarPoly V = ∑ F ∈ dependencyFinset V,
      MvPolynomial.X 0 ^ posCount F * MvPolynomial.X 1 ^ negCount F *
        MvPolynomial.X 2 ^ zeroCount F := by
  rfl

/-- Support bound on `fCount`: under general position, `f_{s,t}(V) = 0` unless
`s ≤ r - 1` (i.e. `s < r`) and `t ≤ n - s`. -/
lemma fCount_eq_zero_of_not_bounds {n r : ℕ} {V : Fin n → Fin r → ℝ}
    (hV : TauCeti.InGeneralPosition V) {s t : ℕ}
    (hnot : ¬ (s < r ∧ t ≤ n - s)) :
    fCount V s t = 0 := by
  classical
  rw [fCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro F hF ⟨hs, ht⟩
  rw [mem_dissectionFinset_iff, mem_dissectionPatterns_iff] at hF
  obtain ⟨u, hu, hFu⟩ := hF
  have hzero_lt : zeroCount F < r := by
    by_contra hge
    push Not at hge
    let zeros : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ F i = 0
    have hcard : r ≤ zeros.card := by simpa [zeroCount_def] using hge
    obtain ⟨sub, hsub_ss, hsub_card⟩ := Finset.exists_subset_card_eq hcard
    have hsub_fcard : Fintype.card sub = r := by simpa using hsub_card
    let eqv : Fin r ≃ sub := (Fintype.equivFinOfCardEq hsub_fcard).symm
    let e : Fin r → Fin n := fun j ↦ (eqv j).1
    have he_inj : Function.Injective e := fun a b h ↦ eqv.injective (Subtype.ext h)
    have hdet : (Matrix.of fun j k ↦ V (e j) k).det ≠ 0 :=
      (TauCeti.inGeneralPosition_iff_det_ne_zero.mp hV) e he_inj
    have horth : ∀ j : Fin r, u ⬝ᵥ V (e j) = 0 := fun j ↦ by
      have hj : e j ∈ zeros := hsub_ss (eqv j).2
      have h0 : F (e j) = 0 := (Finset.mem_filter.mp hj).2
      exact sign_eq_zero_iff.mp ((hFu (e j)).symm.trans h0)
    have hM : (Matrix.of fun j k ↦ V (e j) k) *ᵥ u = 0 := by
      ext j
      have hj := horth j
      rw [dotProduct_comm] at hj
      exact hj
    exact hu (Matrix.eq_zero_of_mulVec_eq_zero hdet hM)
  have hsum := zeroCount_add_negCount_add_posCount F
  exact hnot ⟨hs ▸ hzero_lt, by omega⟩

/-- Expansion of `fPoly V` as a sum over `0 ≤ s < r` and `0 ≤ t ≤ n` with coefficients `fCount`. -/
theorem fPoly_eq_sum {n r : ℕ} {V : Fin n → Fin r → ℝ}
    (hV : TauCeti.InGeneralPosition V) :
    fPoly V = ∑ s ∈ Finset.range r, ∑ t ∈ Finset.range (n + 1),
      MvPolynomial.C (fCount V s t : ℤ) * MvPolynomial.X 0 ^ s * MvPolynomial.X 1 ^ t := by
  classical
  rw [fPoly_def]
  have hpart :
      dissectionFinset V = (Finset.range r).biUnion fun s ↦
        (Finset.range (n + 1)).biUnion fun t ↦
          (dissectionFinset V).filter fun F ↦ zeroCount F = s ∧ negCount F = t := by
    ext F
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    constructor
    · intro hF
      refine ⟨zeroCount F, ?_, negCount F, Nat.lt_succ_of_le (negCount_le F), hF, rfl, rfl⟩
      by_contra hge
      push Not at hge
      have hz := fCount_eq_zero_of_not_bounds hV (s := zeroCount F) (t := negCount F)
        (fun h ↦ not_lt_of_ge hge h.1)
      rw [fCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hz
      exact hz hF ⟨rfl, rfl⟩
    · rintro ⟨s, _, t, _, hF, _⟩; exact hF
  conv_lhs => rw [hpart]
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hterm : ∑ F ∈ (dissectionFinset V).filter (fun F ↦ zeroCount F = s ∧ negCount F = t),
          (MvPolynomial.X 0 ^ zeroCount F * MvPolynomial.X 1 ^ negCount F : MvPolynomial (Fin 2) ℤ)
          = ∑ _F ∈ (dissectionFinset V).filter (fun F ↦ zeroCount F = s ∧ negCount F = t),
              (MvPolynomial.X 0 ^ s * MvPolynomial.X 1 ^ t : MvPolynomial (Fin 2) ℤ) := by
        refine Finset.sum_congr rfl fun F hF ↦ ?_
        obtain ⟨hs', ht'⟩ := (Finset.mem_filter.mp hF).2
        rw [hs', ht']
      rw [hterm, Finset.sum_const, ← fCount_def, nsmul_eq_mul]
      simp [mul_assoc]
    · intro t₁ _ t₂ _ hne
      exact Finset.disjoint_filter.mpr fun F _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ hne (h1.symm.trans h2)
  · intro s₁ _ s₂ _ hne
    refine Finset.disjoint_left.mpr fun F h1 h2 ↦ ?_
    simp only [Finset.mem_biUnion, Finset.mem_filter] at h1 h2
    obtain ⟨_, _, _, h1s, _⟩ := h1
    obtain ⟨_, _, _, h2s, _⟩ := h2
    exact hne (h1s.symm.trans h2s)

/-- Support bound on `fStarCount`: under general position (`r ≤ n`), `f^*_{s,t}(V) = 0` unless
`r + 1 ≤ s ≤ n` and `t ≤ s`. -/
lemma fStarCount_eq_zero_of_not_bounds {n r : ℕ} {V : Fin n → Fin r → ℝ}
    (hrn : r ≤ n) (hV : TauCeti.InGeneralPosition V) {s t : ℕ}
    (hnot : ¬ (r + 1 ≤ s ∧ s ≤ n ∧ t ≤ s)) :
    fStarCount V s t = 0 := by
  classical
  rw [fStarCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro F hF ⟨hs, ht⟩
  rw [mem_dependencyFinset_iff, mem_dependencyPatterns_iff] at hF
  obtain ⟨c, hc0, hsum, hFc⟩ := hF
  have hle_n : posCount F + negCount F ≤ n := by
    have := zeroCount_add_negCount_add_posCount F; omega
  have hgt_r : r + 1 ≤ posCount F + negCount F := by
    by_contra hle_r
    push Not at hle_r
    let supp : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ F i ≠ 0
    have hcard_supp : supp.card = posCount F + negCount F := by
      rw [posCount_def, negCount_def]
      have hdisj : Disjoint (Finset.univ.filter fun i : Fin n ↦ F i = 1)
          (Finset.univ.filter fun i : Fin n ↦ F i = -1) := by
        rw [Finset.disjoint_filter]
        intro i _ h1 h2; rw [h1] at h2; revert h2; decide
      have hu : supp = (Finset.univ.filter fun i : Fin n ↦ F i = 1) ∪
          (Finset.univ.filter fun i : Fin n ↦ F i = -1) := by
        ext i; simp only [supp, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
        generalize F i = sg; cases sg <;> decide
      rw [hu, Finset.card_union_of_disjoint hdisj]
    have hli := linearIndependent_of_inGeneralPosition hrn hV (s := supp) (by omega)
    have hsum_supp : (∑ i : supp, c i.1 • V i.1) = 0 := by
      rw [Finset.sum_coe_sort supp (fun i ↦ c i • V i)]
      have hsub : ∑ i ∈ supp, c i • V i = ∑ i : Fin n, c i • V i := by
        refine Finset.sum_subset (Finset.subset_univ supp) fun i _ hi ↦ ?_
        have hFi : F i = 0 := by simpa [supp] using hi
        have hci : c i = 0 := sign_eq_zero_iff.mp ((hFc i).symm.trans hFi)
        simp [hci]
      rw [hsub, hsum]
    have hc_supp := Fintype.linearIndependent_iff.mp hli (fun i ↦ c i.1) hsum_supp
    apply hc0
    ext i
    by_cases hi : i ∈ supp
    · exact hc_supp ⟨i, hi⟩
    · have hFi : F i = 0 := by simpa [supp] using hi
      exact sign_eq_zero_iff.mp ((hFc i).symm.trans hFi)
  exact hnot ⟨hs ▸ hgt_r, hs ▸ hle_n, by omega⟩

/-- Expansion of `fStarPoly V` as a sum over `s, t ≤ n` with `fStarCount` coefficients. -/
theorem fStarPoly_eq_sum {n r : ℕ} (V : Fin n → Fin r → ℝ) :
    fStarPoly V = ∑ s ∈ Finset.range (n + 1), ∑ t ∈ Finset.range (n + 1),
      MvPolynomial.C (fStarCount V s t : ℤ) *
        MvPolynomial.X 0 ^ (n - s) * MvPolynomial.X 1 ^ t := by
  classical
  rw [fStarPoly_def]
  have hpart :
      dependencyFinset V = (Finset.range (n + 1)).biUnion fun s ↦
        (Finset.range (n + 1)).biUnion fun t ↦
          (dependencyFinset V).filter fun F ↦ posCount F + negCount F = s ∧ negCount F = t := by
    ext F
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    constructor
    · intro hF
      have hsum := zeroCount_add_negCount_add_posCount F
      exact ⟨posCount F + negCount F, by omega, negCount F, by omega, hF, rfl, rfl⟩
    · rintro ⟨s, _, t, _, hF, _⟩; exact hF
  conv_lhs => rw [hpart]
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hterm : ∑ F ∈ (dependencyFinset V).filter
            (fun F ↦ posCount F + negCount F = s ∧ negCount F = t),
          (MvPolynomial.X 0 ^ zeroCount F * MvPolynomial.X 1 ^ negCount F : MvPolynomial (Fin 2) ℤ)
          = ∑ _F ∈ (dependencyFinset V).filter
              (fun F ↦ posCount F + negCount F = s ∧ negCount F = t),
              (MvPolynomial.X 0 ^ (n - s) * MvPolynomial.X 1 ^ t : MvPolynomial (Fin 2) ℤ) := by
        refine Finset.sum_congr rfl fun F hF ↦ ?_
        obtain ⟨hs', ht'⟩ := (Finset.mem_filter.mp hF).2
        have hzero : zeroCount F = n - s := by
          have := zeroCount_add_negCount_add_posCount F; omega
        rw [hzero, ht']
      rw [hterm, Finset.sum_const, ← fStarCount_def, nsmul_eq_mul]
      simp [mul_assoc]
    · intro t₁ _ t₂ _ hne
      exact Finset.disjoint_filter.mpr fun F _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ hne (h1.symm.trans h2)
  · intro s₁ _ s₂ _ hne
    refine Finset.disjoint_left.mpr fun F h1 h2 ↦ ?_
    simp only [Finset.mem_biUnion, Finset.mem_filter] at h1 h2
    obtain ⟨_, _, _, h1s, _⟩ := h1
    obtain ⟨_, _, _, h2s, _⟩ := h2
    exact hne (h1s.symm.trans h2s)

/-- Relating `pPoly V` and `fPoly V`: `pPoly V (x, y, z)` evaluated at `(1, y, x)` is
`fPoly V (x, y)`. -/
lemma pPoly_eval_one_eq_fPoly {n r : ℕ} (V : Fin n → Fin r → ℝ) :
    MvPolynomial.eval₂Hom MvPolynomial.C ![1, MvPolynomial.X 1, MvPolynomial.X 0] (pPoly V) =
      fPoly V := by
  classical
  rw [pPoly_def, fPoly_def, map_sum]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  simp [mul_comm]

lemma pPoly_eq_fPoly_homog {n r : ℕ} (V : Fin n → Fin r → ℝ) :
    pPoly V = ∑ F ∈ dissectionFinset V,
      MvPolynomial.X 0 ^ (n - zeroCount F - negCount F) *
        MvPolynomial.X 1 ^ negCount F * MvPolynomial.X 2 ^ zeroCount F := by
  rw [pPoly_def]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  have hsum := zeroCount_add_negCount_add_posCount F
  have hpos : posCount F = n - zeroCount F - negCount F := by omega
  rw [hpos]

lemma pStarPoly_eval_one_eq_fStarPoly {n r : ℕ} (V : Fin n → Fin r → ℝ) :
    MvPolynomial.eval₂Hom MvPolynomial.C ![1, MvPolynomial.X 1, MvPolynomial.X 0] (pStarPoly V) =
      fStarPoly V := by
  classical
  rw [pStarPoly_def, fStarPoly_def, map_sum]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  simp [mul_comm]

/-! ### 6. Antipodal Symmetry (Observation `obs:f-antipodal-symm`) -/

/-- Antipodal symmetry (matrix form):
`f_{s,t}(V) = f_{s, n - s - t}(V)` for all `s, t` with `s + t ≤ n`. -/
theorem fCount_antipodal {n r : ℕ} (V : Fin n → Fin r → ℝ) {s t : ℕ} (hst : s + t ≤ n) :
    fCount V s t = fCount V s (n - s - t) := by
  classical
  rw [fCount_def, fCount_def]
  refine Finset.card_bij (fun F _ ↦ -F) (fun F hF ↦ ?_) (fun F₁ _ F₂ _ h ↦ neg_inj.mp h)
    (fun G hG ↦ ?_)
  · simp only [Finset.mem_filter, mem_dissectionFinset_iff] at hF ⊢
    rcases hF with ⟨hmem, hs, ht⟩
    have hsum := zeroCount_add_negCount_add_posCount F
    exact ⟨(neg_mem_dissectionPatterns_iff V F).mpr hmem, by simpa using hs, by simp; omega⟩
  · simp only [Finset.mem_filter, mem_dissectionFinset_iff] at hG
    rcases hG with ⟨hmem, hs, ht⟩
    have hsum := zeroCount_add_negCount_add_posCount G
    refine ⟨-G, ?_, neg_neg G⟩
    simp only [Finset.mem_filter, mem_dissectionFinset_iff]
    exact ⟨(neg_mem_dissectionPatterns_iff V G).mpr hmem, by simpa using hs, by simp; omega⟩

/-- Antipodal symmetry (trivariate polynomial form):
`p_V(x, y, z) = p_V(y, x, z)` (equivalently `f_V(x, y) = y^n f_V(x/y, 1/y)`). -/
theorem pPoly_antipodal {n r : ℕ} (V : Fin n → Fin r → ℝ) :
    MvPolynomial.rename ![1, 0, 2] (pPoly V) = pPoly V := by
  classical
  rw [pPoly_def, map_sum]
  symm
  refine Finset.sum_bij (fun F _ ↦ -F) (fun F hF ↦ ?_) (fun F₁ _ F₂ _ h ↦ neg_inj.mp h)
    (fun G hG ↦ ?_) (fun F _ ↦ ?_)
  · exact (mem_dissectionFinset_iff V (-F)).mpr
      ((neg_mem_dissectionPatterns_iff V F).mpr ((mem_dissectionFinset_iff V F).mp hF))
  · exact ⟨-G, (mem_dissectionFinset_iff V (-G)).mpr
      ((neg_mem_dissectionPatterns_iff V G).mpr ((mem_dissectionFinset_iff V G).mp hG)),
      neg_neg G⟩
  · simp [mul_comm, mul_assoc]

/-- Antipodal symmetry (polynomial term form): swapping `y^{|F_-|}` for
`y^{|F_+|}` leaves `f_V(x, y)` unchanged. -/
theorem fPoly_antipodal_posCount {n r : ℕ} (V : Fin n → Fin r → ℝ) :
    ∑ F ∈ dissectionFinset V, MvPolynomial.X 0 ^ zeroCount F * MvPolynomial.X 1 ^ posCount F =
      fPoly V := by
  classical
  rw [fPoly_def]
  symm
  refine Finset.sum_bij (fun F _ ↦ -F) (fun F hF ↦ ?_) (fun F₁ _ F₂ _ h ↦ neg_inj.mp h)
    (fun G hG ↦ ?_) (fun F _ ↦ ?_)
  · exact (mem_dissectionFinset_iff V (-F)).mpr
      ((neg_mem_dissectionPatterns_iff V F).mpr ((mem_dissectionFinset_iff V F).mp hF))
  · exact ⟨-G, (mem_dissectionFinset_iff V (-G)).mpr
      ((neg_mem_dissectionPatterns_iff V G).mpr ((mem_dissectionFinset_iff V G).mp hG)),
      neg_neg G⟩
  · simp

/-- Antipodal symmetry (rational substitution form): over any commutative field `K`
with `y ≠ 0`, `y^n * f_V(x / y, 1 / y) = f_V(x, y)`. -/
theorem fPoly_eval_antipodal {K : Type*} [Field K] {n r : ℕ} (V : Fin n → Fin r → ℝ)
    (x y : K) (hy : y ≠ 0) :
    y ^ n * MvPolynomial.eval₂ (Int.castRingHom K) ![x / y, y⁻¹] (fPoly V) =
      MvPolynomial.eval₂ (Int.castRingHom K) ![x, y] (fPoly V) := by
  classical
  conv_rhs => rw [← fPoly_antipodal_posCount V]
  rw [fPoly_def, ← MvPolynomial.coe_eval₂Hom, ← MvPolynomial.coe_eval₂Hom,
    map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  simp only [map_mul, map_pow, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  have hsum := zeroCount_add_negCount_add_posCount F
  rw [div_eq_mul_inv, mul_pow, inv_pow, inv_pow]
  have hpow : y ^ n = y ^ zeroCount F * y ^ negCount F * y ^ posCount F := by
    rw [← pow_add, ← pow_add, hsum]
  rw [hpow]
  have hy0 : y ^ zeroCount F ≠ 0 := pow_ne_zero _ hy
  have hy1 : y ^ negCount F ≠ 0 := pow_ne_zero _ hy
  field_simp

end FacePolynomials

end Papers.arxiv_2504_07752
