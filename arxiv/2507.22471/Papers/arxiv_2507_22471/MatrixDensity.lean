module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janos Pach, Gabor Tardos, "Is the space of
   reachable particle configurations dense?", arXiv:2507.22471,
   https://arxiv.org/abs/2507.22471. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Topology.Instances.Matrix
public import Papers.arxiv_2507_22471.Defs
public import Papers.arxiv_2507_22471.StepMatrices

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Density of the Good-Matrix Orbit

This module formalizes Section 3 and the good-matrix orbit density criterion from Pach and Tardos,
*Is the space of reachable particle configurations dense?* (`arXiv:2507.22471`), in Lean with
standard axioms.

## Main declarations

- `goodMatrixOrbit`, `mem_goodMatrixOrbit_iff`, `self_mem_goodMatrixOrbit`: the right orbit
  `{P * A | A good}` of a `d × n` real matrix `P` under good integer matrices.
- `matrixColsHomeomorph`, `matrixEntriesHomeomorph`, `dense_goodMatrixOrbit_iff_forall_entry`,
  `dense_goodMatrixOrbit_iff_forall_col`: entrywise and columnwise `ε`-approximation
  characterizations of topological density in `Matrix (Fin d) (Fin n) ℝ`.
- `exists_primitive_mod4_norm_lt`, `exists_goodMatrix_mulVec_single_last`,
  `exists_orthogonal_mulVec_last`, `dense_generatedAddSubgroup_submatrix`,
  `dense_goodMatrixOrbit_submatrix`, `isGoodMatrix_mul_blockLowerExtend`,
  `exists_goodMatrix_approx_zero_last_col`: inductive reduction steps producing a small nonzero
  column, an orthogonal rotation, a dense submatrix problem, and approximations of matrices with
  zero last column.
- `dense_goodMatrixOrbit_of_dense_generatedAddSubgroup`,
  `dense_generatedAddSubgroup_of_dense_goodMatrixOrbit`,
  `dense_generatedAddSubgroup_iff_dense_goodMatrixOrbit`: equivalence between density of `G(P)` in
  `ℝ^d` and density of `{P * A | A good}` in `Matrix (Fin d) (Fin n) ℝ`.

## Source correspondence

- Section 1 (`\label{fo}`, `dense073025.tex`, lines 120–126):
  `dense_generatedAddSubgroup_iff_dense_goodMatrixOrbit`.
- Section 3, Claim 3.1 (`\label{claim1}`, lines 223–229): `exists_primitive_mod4_norm_lt`.
- Section 3, Claim 3.2 (`\label{claim2}`, lines 232–234): `exists_goodMatrix_mulVec_single_last`.
- Section 3, orthogonal reduction (lines 236–242): `exists_orthogonal_mulVec_last`.
- Section 3, Claim 3.3 (`\label{claim3}`, lines 246–252): `dense_generatedAddSubgroup_submatrix`.
- Section 3, Claim 3.4 (`\label{claim4}`, lines 256–258): `dense_goodMatrixOrbit_submatrix`.
- Section 3, Claim 3.5 (`\label{claim5}`, lines 265–267): `isGoodMatrix_mul_blockLowerExtend`.
- Section 3, Claim 3.6 (`\label{claim6}`, lines 276–282): `exists_goodMatrix_approx_zero_last_col`.
- Section 3, full proof (`\label{fo}`, lines 215–222, 285–299):
  `dense_goodMatrixOrbit_of_dense_generatedAddSubgroup`,
  `dense_generatedAddSubgroup_of_dense_goodMatrixOrbit`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_22471

open Matrix

/-! ### Private matrix and topology helpers -/

private lemma map_intCast_mul {m k n : ℕ} (A : Matrix (Fin m) (Fin k) ℤ)
    (B : Matrix (Fin k) (Fin n) ℤ) :
    (A * B).map (Int.cast : ℤ → ℝ) = A.map Int.cast * B.map Int.cast := by
  ext r c
  simp [Matrix.mul_apply]

private lemma map_intCast_one (n : ℕ) :
    (1 : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → ℝ) = 1 := by
  ext r c
  simp [Matrix.one_apply]

private lemma homeomorph_dense_image_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (s : Set X) : Dense (e '' s) ↔ Dense s := by
  rw [dense_iff_inter_open, dense_iff_inter_open]
  constructor
  · intro h U hU hUne
    obtain ⟨y, hyU, hy⟩ := h (e.symm ⁻¹' U) (hU.preimage e.symm.continuous)
      ⟨e hUne.some, by simpa using hUne.some_mem⟩
    rcases hy with ⟨x, hx, rfl⟩
    exact ⟨x, by simpa using hyU, hx⟩
  · intro h V hV hVne
    obtain ⟨x, hxV, hxs⟩ := h (e ⁻¹' V) (hV.preimage e.continuous)
      ⟨e.symm hVne.some, by simpa using hVne.some_mem⟩
    exact ⟨e x, hxV, ⟨x, hxs, rfl⟩⟩

private lemma colPoint_mul_left {d d' n : ℕ} (O : Matrix (Fin d') (Fin d) ℝ)
    (M : Matrix (Fin d) (Fin n) ℝ) (j : Fin n) :
    colPoint (O * M) j = WithLp.toLp 2 (O *ᵥ (colPoint M j).ofLp) := by
  ext r
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

private lemma toLp_mulVec_evalIntVec {d n : ℕ} (O : Matrix (Fin d) (Fin d) ℝ)
    (P : Matrix (Fin d) (Fin n) ℝ) (v : Fin n → ℤ) :
    WithLp.toLp 2 (O *ᵥ (evalIntVec P v).ofLp) = evalIntVec (O * P) v := by
  have hv : (evalIntVec P v).ofLp = P *ᵥ fun j ↦ (v j : ℝ) := funext (evalIntVec_ofLp P v)
  ext r
  simp [hv, Matrix.mulVec_mulVec]

private lemma norm_toLp_mulVec_of_orth {d : ℕ} {O : Matrix (Fin d) (Fin d) ℝ}
    (hO : Oᵀ * O = 1) (x : ParticlePoint d) :
    ‖WithLp.toLp 2 (O *ᵥ x.ofLp)‖ = ‖x‖ := by
  have hsq : ‖WithLp.toLp 2 (O *ᵥ x.ofLp)‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    have hdot : ∀ a : Fin d → ℝ, (∑ i : Fin d, (a i) ^ 2) = a ⬝ᵥ a := fun a ↦ by
      simp [dotProduct, sq]
    change (∑ i : Fin d, ((O *ᵥ x.ofLp) i) ^ 2) = ∑ i : Fin d, (x i) ^ 2
    rw [hdot (O *ᵥ x.ofLp), hdot x.ofLp]
    calc
      (O *ᵥ x.ofLp) ⬝ᵥ (O *ᵥ x.ofLp)
          = ((O *ᵥ x.ofLp) ᵥ* O) ⬝ᵥ x.ofLp := by
        rw [Matrix.dotProduct_mulVec (O *ᵥ x.ofLp) O x.ofLp]
      _ = (x.ofLp ᵥ* (Oᵀ * O)) ⬝ᵥ x.ofLp := by
        rw [← Matrix.vecMul_transpose O x.ofLp, Matrix.vecMul_vecMul]
      _ = (x.ofLp ᵥ* (1 : Matrix (Fin d) (Fin d) ℝ)) ⬝ᵥ x.ofLp := by rw [hO]
      _ = x.ofLp ⬝ᵥ x.ofLp := by rw [Matrix.vecMul_one]
  exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg _))
    (le_of_sq_le_sq hsq.symm.le (norm_nonneg _))

private lemma dist_colPoint_mul_left_of_orth {d n : ℕ} {O : Matrix (Fin d) (Fin d) ℝ}
    (hO : Oᵀ * O = 1) (M N : Matrix (Fin d) (Fin n) ℝ) (j : Fin n) :
    dist (colPoint (O * M) j) (colPoint (O * N) j) = dist (colPoint M j) (colPoint N j) := by
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : colPoint (O * M) j - colPoint (O * N) j =
      WithLp.toLp 2 (O *ᵥ (colPoint M j - colPoint N j).ofLp) := by
    ext r
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
  rw [hsub, norm_toLp_mulVec_of_orth hO]

private lemma even_sum_univ {α : Type*} (s : Finset α) (f : α → ℤ)
    (hf : ∀ x ∈ s, Even (f x)) : Even (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

/-! ### Good-matrix orbit and matrix topology -/

/-- The right orbit `{P * A | A good}` of a `d × n` real matrix `P` under good integer matrices.
-/
def goodMatrixOrbit {d n : ℕ} (P : Matrix (Fin d) (Fin n) ℝ) :
    Set (Matrix (Fin d) (Fin n) ℝ) :=
  {Q | ∃ A : Matrix (Fin n) (Fin n) ℤ, IsGoodMatrix A ∧ Q = P * A.map (Int.cast : ℤ → ℝ)}

/-- Unfolding lemma for `goodMatrixOrbit`. -/
theorem goodMatrixOrbit_def {d n : ℕ} (P : Matrix (Fin d) (Fin n) ℝ) :
    goodMatrixOrbit P =
      {Q | ∃ A : Matrix (Fin n) (Fin n) ℤ,
        IsGoodMatrix A ∧ Q = P * A.map (Int.cast : ℤ → ℝ)} := by
  unfold goodMatrixOrbit
  rfl

/-- Membership in `goodMatrixOrbit P` means having the form `P * A.map Int.cast` for a good
integer matrix `A`. -/
@[simp]
theorem mem_goodMatrixOrbit_iff {d n : ℕ} (P Q : Matrix (Fin d) (Fin n) ℝ) :
    Q ∈ goodMatrixOrbit P ↔
      ∃ A : Matrix (Fin n) (Fin n) ℤ, IsGoodMatrix A ∧ Q = P * A.map (Int.cast : ℤ → ℝ) := by
  rw [goodMatrixOrbit_def]
  rfl

/-- Every matrix `P` belongs to its own good-matrix orbit. -/
theorem self_mem_goodMatrixOrbit {d n : ℕ} (P : Matrix (Fin d) (Fin n) ℝ) :
    P ∈ goodMatrixOrbit P := by
  rw [mem_goodMatrixOrbit_iff]
  exact ⟨1, IsGoodMatrix.one, by rw [map_intCast_one, Matrix.mul_one]⟩

/-- The good-matrix orbit of `P` is closed under right multiplication by good integer matrices.
-/
theorem goodMatrixOrbit_mul_mem {d n : ℕ} {P Q : Matrix (Fin d) (Fin n) ℝ}
    (hQ : Q ∈ goodMatrixOrbit P) {B : Matrix (Fin n) (Fin n) ℤ} (hB : IsGoodMatrix B) :
    Q * B.map (Int.cast : ℤ → ℝ) ∈ goodMatrixOrbit P := by
  rw [mem_goodMatrixOrbit_iff] at hQ ⊢
  rcases hQ with ⟨A, hA, rfl⟩
  refine ⟨A * B, hA.mul hB, ?_⟩
  rw [map_intCast_mul, Matrix.mul_assoc]

/-- Canonical homeomorphism identifying a `d × n` real matrix with the tuple of its `n` columns
in `ParticlePoint d`. -/
def matrixColsHomeomorph (d n : ℕ) :
    Matrix (Fin d) (Fin n) ℝ ≃ₜ (Fin n → ParticlePoint d) where
  toFun M := colPoint M
  invFun f := Matrix.of fun r j ↦ f j r
  left_inv M := by
    ext r j
    rfl
  right_inv f := by
    ext j r
    rfl
  continuous_toFun := continuous_pi fun j ↦
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun r ↦ continuous_id.matrix_elem r j)
  continuous_invFun := continuous_matrix fun r j ↦
    (PiLp.continuous_apply 2 _ r).comp (continuous_apply j)

/-- Pointwise evaluation of `matrixColsHomeomorph`. -/
@[simp]
theorem matrixColsHomeomorph_apply (d n : ℕ) (M : Matrix (Fin d) (Fin n) ℝ) :
    matrixColsHomeomorph d n M = colPoint M := by
  unfold matrixColsHomeomorph
  rfl

/-- Pointwise evaluation of `(matrixColsHomeomorph d n).symm`. -/
@[simp]
theorem matrixColsHomeomorph_symm_apply (d n : ℕ) (f : Fin n → ParticlePoint d) (r : Fin d)
    (j : Fin n) :
    (matrixColsHomeomorph d n).symm f r j = f j r := by
  unfold matrixColsHomeomorph
  rfl

/-- Canonical homeomorphism between `Matrix (Fin d) (Fin n) ℝ` and `Fin d → Fin n → ℝ`. -/
def matrixEntriesHomeomorph (d n : ℕ) :
    Matrix (Fin d) (Fin n) ℝ ≃ₜ (Fin d → Fin n → ℝ) where
  toFun M := M
  invFun f := Matrix.of f
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_pi fun r ↦ continuous_pi fun j ↦ continuous_id.matrix_elem r j
  continuous_invFun := continuous_matrix fun r j ↦ (continuous_apply j).comp (continuous_apply r)

/-- Pointwise evaluation of `matrixEntriesHomeomorph`. -/
@[simp]
theorem matrixEntriesHomeomorph_apply (d n : ℕ) (M : Matrix (Fin d) (Fin n) ℝ) :
    matrixEntriesHomeomorph d n M = M := by
  unfold matrixEntriesHomeomorph
  rfl

/-- Pointwise evaluation of `(matrixEntriesHomeomorph d n).symm`. -/
@[simp]
theorem matrixEntriesHomeomorph_symm_apply (d n : ℕ) (f : Fin d → Fin n → ℝ) :
    (matrixEntriesHomeomorph d n).symm f = Matrix.of f := by
  unfold matrixEntriesHomeomorph
  rfl

/-- A set of `d × n` real matrices is dense if and only if every target matrix can be
approximated strictly within `ε` in every entry. -/
theorem dense_matrix_iff_forall_entry {d n : ℕ} (S : Set (Matrix (Fin d) (Fin n) ℝ)) :
    Dense S ↔ ∀ (Q : Matrix (Fin d) (Fin n) ℝ) {ε : ℝ}, 0 < ε →
      ∃ M ∈ S, ∀ (r : Fin d) (j : Fin n), |M r j - Q r j| < ε := by
  rw [← homeomorph_dense_image_iff (matrixEntriesHomeomorph d n) S, dense_iff_inter_open]
  constructor
  · intro h Q ε hε
    let Q' : Fin d → Fin n → ℝ := matrixEntriesHomeomorph d n Q
    obtain ⟨f, hfball, hfmem⟩ :=
      h (Metric.ball Q' ε) Metric.isOpen_ball ⟨Q', Metric.mem_ball_self hε⟩
    rcases hfmem with ⟨M, hMS, rfl⟩
    refine ⟨M, hMS, fun r j ↦ ?_⟩
    rw [Metric.mem_ball, dist_pi_lt_iff hε] at hfball
    have hrow := hfball r
    rw [dist_pi_lt_iff hε] at hrow
    exact Real.dist_eq _ _ ▸ hrow j
  · intro h U hU hUne
    obtain ⟨f, hfU⟩ := hUne
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU f hfU
    obtain ⟨M, hMS, hdist⟩ := h ((matrixEntriesHomeomorph d n).symm f) hε
    refine ⟨matrixEntriesHomeomorph d n M, hball ?_, ⟨M, hMS, rfl⟩⟩
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro r
    rw [dist_pi_lt_iff hε]
    intro j
    simpa [Real.dist_eq] using hdist r j

/-- A set of `d × n` real matrices is dense if and only if every target matrix can be
approximated strictly within `ε` in Euclidean distance in every column. -/
theorem dense_matrix_iff_forall_col {d n : ℕ} (S : Set (Matrix (Fin d) (Fin n) ℝ)) :
    Dense S ↔ ∀ (Q : Matrix (Fin d) (Fin n) ℝ) {ε : ℝ}, 0 < ε →
      ∃ M ∈ S, ∀ j : Fin n, dist (colPoint M j) (colPoint Q j) < ε := by
  rw [← homeomorph_dense_image_iff (matrixColsHomeomorph d n) S, dense_iff_inter_open]
  constructor
  · intro h Q ε hε
    let Q' : Fin n → ParticlePoint d := matrixColsHomeomorph d n Q
    obtain ⟨f, hfball, hfmem⟩ :=
      h (Metric.ball Q' ε) Metric.isOpen_ball ⟨Q', Metric.mem_ball_self hε⟩
    rcases hfmem with ⟨M, hMS, rfl⟩
    refine ⟨M, hMS, fun j ↦ ?_⟩
    rw [Metric.mem_ball, dist_pi_lt_iff hε] at hfball
    exact hfball j
  · intro h U hU hUne
    obtain ⟨f, hfU⟩ := hUne
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU f hfU
    obtain ⟨M, hMS, hdist⟩ := h ((matrixColsHomeomorph d n).symm f) hε
    refine ⟨matrixColsHomeomorph d n M, hball ?_, ⟨M, hMS, rfl⟩⟩
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro j
    have hcol : colPoint ((matrixColsHomeomorph d n).symm f) j = f j := by
      ext r
      simp
    have hj := hdist j
    rw [hcol] at hj
    simpa [matrixColsHomeomorph_apply] using hj

/-- The good-matrix orbit of `P` is dense if and only if every matrix `Q` can be approximated
strictly within `ε` entrywise by `P * A.map Int.cast` with `A` good. -/
theorem dense_goodMatrixOrbit_iff_forall_entry {d n : ℕ} (P : Matrix (Fin d) (Fin n) ℝ) :
    Dense (goodMatrixOrbit P) ↔ ∀ (Q : Matrix (Fin d) (Fin n) ℝ) {ε : ℝ}, 0 < ε →
      ∃ A : Matrix (Fin n) (Fin n) ℤ, IsGoodMatrix A ∧
        ∀ (r : Fin d) (j : Fin n), |(P * A.map (Int.cast : ℤ → ℝ)) r j - Q r j| < ε := by
  rw [dense_matrix_iff_forall_entry]
  refine ⟨fun h Q ε hε ↦ ?_, fun h Q ε hε ↦ ?_⟩
  · obtain ⟨M, hM, hdist⟩ := h Q hε
    rw [mem_goodMatrixOrbit_iff] at hM
    rcases hM with ⟨A, hA, rfl⟩
    exact ⟨A, hA, hdist⟩
  · obtain ⟨A, hA, hdist⟩ := h Q hε
    exact ⟨P * A.map (Int.cast : ℤ → ℝ), (mem_goodMatrixOrbit_iff _ _).mpr ⟨A, hA, rfl⟩, hdist⟩

/-- The good-matrix orbit of `P` is dense if and only if every matrix `Q` can be approximated
strictly within `ε` in Euclidean norm in every column by `P * A.map Int.cast` with `A` good. -/
theorem dense_goodMatrixOrbit_iff_forall_col {d n : ℕ} (P : Matrix (Fin d) (Fin n) ℝ) :
    Dense (goodMatrixOrbit P) ↔ ∀ (Q : Matrix (Fin d) (Fin n) ℝ) {ε : ℝ}, 0 < ε →
      ∃ A : Matrix (Fin n) (Fin n) ℤ, IsGoodMatrix A ∧
        ∀ j : Fin n, dist (colPoint (P * A.map (Int.cast : ℤ → ℝ)) j) (colPoint Q j) < ε := by
  rw [dense_matrix_iff_forall_col]
  refine ⟨fun h Q ε hε ↦ ?_, fun h Q ε hε ↦ ?_⟩
  · obtain ⟨M, hM, hdist⟩ := h Q hε
    rw [mem_goodMatrixOrbit_iff] at hM
    rcases hM with ⟨A, hA, rfl⟩
    exact ⟨A, hA, hdist⟩
  · obtain ⟨A, hA, hdist⟩ := h Q hε
    exact ⟨P * A.map (Int.cast : ℤ → ℝ), (mem_goodMatrixOrbit_iff _ _).mpr ⟨A, hA, rfl⟩, hdist⟩

/-- The good-matrix orbit of `P` is dense if and only if every matrix `Q` can be approximated
within `ε` in Euclidean norm in every column by `P * A.map Int.cast` with `A` good. -/
theorem dense_goodMatrixOrbit_iff_forall_col_le {d n : ℕ} (P : Matrix (Fin d) (Fin n) ℝ) :
    Dense (goodMatrixOrbit P) ↔ ∀ (Q : Matrix (Fin d) (Fin n) ℝ) {ε : ℝ}, 0 < ε →
      ∃ A : Matrix (Fin n) (Fin n) ℤ, IsGoodMatrix A ∧
        ∀ j : Fin n, dist (colPoint (P * A.map (Int.cast : ℤ → ℝ)) j) (colPoint Q j) ≤ ε := by
  rw [dense_goodMatrixOrbit_iff_forall_col]
  refine ⟨fun h Q ε hε ↦ ?_, fun h Q ε hε ↦ ?_⟩
  · obtain ⟨A, hA, hdist⟩ := h Q hε
    exact ⟨A, hA, fun j ↦ (hdist j).le⟩
  · obtain ⟨A, hA, hdist⟩ := h Q (half_pos hε)
    exact ⟨A, hA, fun j ↦ (hdist j).trans_lt (half_lt_self hε)⟩

/-! ### Section 3 reduction claims -/

/-- In positive dimension `d`, if `generatedAddSubgroup P` is dense, then for any `η > 0` there
exists a primitive integer vector `v` with all coordinates even except the last coordinate
congruent to `1` modulo `4`, such that `0 < ‖evalIntVec P v‖ < η`. -/
theorem exists_primitive_mod4_norm_lt {d m : ℕ} (hd : 0 < d)
    (P : Matrix (Fin d) (Fin (m + 1)) ℝ)
    (hdense : Dense (generatedAddSubgroup P : Set (ParticlePoint d)))
    {η : ℝ} (hη : 0 < η) :
    ∃ v : Fin (m + 1) → ℤ, IsPrimitiveIntVec v ∧
      evalIntVec P v ≠ 0 ∧ ‖evalIntVec P v‖ < η ∧
      (∀ i : Fin m, Even (v i.castSucc)) ∧ v (Fin.last m) % 4 = 1 := by
  let t : ParticlePoint d := (1 / 2 : ℝ) • colPoint P (Fin.last m)
  let e₀ : ParticlePoint d := EuclideanSpace.single ⟨0, hd⟩ 1
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [e₀, PiLp.single_apply]
    nlinarith [norm_nonneg e₀]
  have hne_open : (Metric.ball t (η / 2) \ {t}).Nonempty := by
    refine ⟨t + (η / 4) • e₀, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, he₀_norm, mul_one,
        Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
    · intro heq
      have hzero : (η / 4) • e₀ = 0 := by
        have hsub := congrArg (fun z ↦ z - t) heq
        simpa using hsub
      have hnorm0 : ‖(η / 4) • e₀‖ = 0 := by rw [hzero, norm_zero]
      rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)] at hnorm0
      linarith
  have hopen : IsOpen (Metric.ball t (η / 2) \ {t}) :=
    Metric.isOpen_ball.sdiff isClosed_singleton
  obtain ⟨x, ⟨hxball, hxne⟩, hxmem⟩ := hdense.inter_open_nonempty _ hopen hne_open
  rw [SetLike.mem_coe, mem_generatedAddSubgroup_iff] at hxmem
  obtain ⟨v₀, rfl⟩ := hxmem
  let v₁ : Fin (m + 1) → ℤ := 2 • v₀ - Pi.single (Fin.last m) 1
  have hv₁_eval : evalIntVec P v₁ = (2 : ℝ) • (evalIntVec P v₀ - t) := by
    rw [evalIntVec_sub, ← two_smul_evalIntVec, evalIntVec_single_one, smul_sub, smul_smul]
    norm_num [t]
  have hv₁_eval_ne : evalIntVec P v₁ ≠ 0 := by
    rw [hv₁_eval]
    exact smul_ne_zero (by norm_num) (sub_ne_zero.mpr hxne)
  have hv₁_norm : ‖evalIntVec P v₁‖ < η := by
    rw [hv₁_eval, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [Metric.mem_ball, dist_eq_norm] at hxball
    linarith
  have hv₁_even : ∀ i : Fin m, Even (v₁ i.castSucc) := fun i ↦ by
    refine ⟨v₀ i.castSucc, ?_⟩
    simp [v₁, Fin.castSucc_ne_last i]
    ring
  have hv₁_last_odd : Odd (v₁ (Fin.last m)) := by
    refine ⟨v₀ (Fin.last m) - 1, ?_⟩
    simp [v₁]
    ring
  have hv₁_ne : v₁ ≠ 0 := by
    intro h0
    have h0last : v₁ (Fin.last m) = 0 := congrFun h0 (Fin.last m)
    rw [h0last] at hv₁_last_odd
    exact Int.not_odd_zero hv₁_last_odd
  let k : ℕ := intVecGcd v₁
  have hk_pos : 0 < k := intVecGcd_pos_iff.mpr hv₁_ne
  have hk_odd : Odd (k : ℤ) := by
    obtain ⟨q, hq⟩ := intVecGcd_dvd v₁ (Fin.last m)
    rw [hq] at hv₁_last_odd
    exact Int.Odd.of_mul_left hv₁_last_odd
  let v₂ : Fin (m + 1) → ℤ := fun i ↦ v₁ i / (k : ℤ)
  have hv₁_eq : v₁ = (k : ℤ) • v₂ := by
    ext i
    exact (Int.mul_ediv_cancel' (intVecGcd_dvd v₁ i)).symm
  have hv₂_prim : IsPrimitiveIntVec v₂ := by
    rw [isPrimitiveIntVec_iff_forall_dvd]
    intro d hdvd
    have hdvd_k : d * (k : ℤ) ∣ (k : ℤ) := dvd_intVecGcd_iff.mpr fun i ↦ by
      rw [hv₁_eq, Pi.smul_apply, smul_eq_mul, mul_comm (k : ℤ) (v₂ i)]
      exact mul_dvd_mul_right (hdvd i) (k : ℤ)
    have hk_ne : (k : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hk_pos.ne'
    exact isUnit_of_dvd_one ((mul_dvd_mul_iff_right hk_ne).mp (by simpa using hdvd_k))
  have hv₂_even : ∀ i : Fin m, Even (v₂ i.castSucc) := fun i ↦ by
    have hmul : Even ((k : ℤ) * v₂ i.castSucc) := by
      have hi : (k : ℤ) * v₂ i.castSucc = v₁ i.castSucc := (congrFun hv₁_eq i.castSucc).symm
      rw [hi]
      exact hv₁_even i
    rcases Int.even_mul.mp hmul with hk_even | hv_even
    · exact False.elim ((Int.not_even_iff_odd.mpr hk_odd) hk_even)
    · exact hv_even
  have hv₂_last_odd : Odd (v₂ (Fin.last m)) := by
    have hi : (k : ℤ) * v₂ (Fin.last m) = v₁ (Fin.last m) := (congrFun hv₁_eq (Fin.last m)).symm
    rw [← hi] at hv₁_last_odd
    exact Int.Odd.of_mul_right hv₁_last_odd
  have hv₁_eval_k : evalIntVec P v₁ = (k : ℝ) • evalIntVec P v₂ := by
    rw [hv₁_eq, evalIntVec_zsmul, Int.cast_natCast]
  have hv₂_eval_ne : evalIntVec P v₂ ≠ 0 := by
    intro h0
    apply hv₁_eval_ne
    rw [hv₁_eval_k, h0, smul_zero]
  have hv₂_norm : ‖evalIntVec P v₂‖ < η := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
    have hnorm_eq : ‖evalIntVec P v₁‖ = (k : ℝ) * ‖evalIntVec P v₂‖ := by
      rw [hv₁_eval_k, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg k)]
    have hle : ‖evalIntVec P v₂‖ ≤ ‖evalIntVec P v₁‖ := by
      rw [hnorm_eq]
      exact le_mul_of_one_le_left (norm_nonneg _) hk1
    exact lt_of_le_of_lt hle hv₁_norm
  have hmod : v₂ (Fin.last m) % 4 = 1 ∨ (-v₂ (Fin.last m)) % 4 = 1 := by
    rcases hv₂_last_odd with ⟨q, hq⟩
    omega
  rcases hmod with h1 | h3
  · exact ⟨v₂, hv₂_prim, hv₂_eval_ne, hv₂_norm, hv₂_even, h1⟩
  · refine ⟨-v₂, ?_, ?_, ?_, fun i ↦ (hv₂_even i).neg, h3⟩
    · rw [isPrimitiveIntVec_iff_forall_dvd] at hv₂_prim ⊢
      intro d hdvd
      exact hv₂_prim d fun i ↦ (dvd_neg.mp (hdvd i))
    · rw [evalIntVec_neg, neg_ne_zero]
      exact hv₂_eval_ne
    · rwa [evalIntVec_neg, norm_neg]

/-- Any primitive integer vector whose coordinates are all even except the last coordinate
congruent to `1` modulo `4` is mapped to the last standard basis vector by a good matrix. -/
theorem exists_goodMatrix_mulVec_single_last {m : ℕ} (v : Fin (m + 1) → ℤ)
    (hv_prim : IsPrimitiveIntVec v) (hv_even : ∀ i : Fin m, Even (v i.castSucc))
    (hv_last : v (Fin.last m) % 4 = 1) :
    ∃ A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ,
      IsGoodMatrix A ∧ A *ᵥ v = Pi.single (Fin.last m) 1 := by
  have hv_ne : v ≠ 0 := by
    intro h0
    have h0last : v (Fin.last m) = 0 := congrFun h0 (Fin.last m)
    omega
  obtain ⟨A, hA, hAv⟩ := exists_goodMatrix_entries_gcd (Nat.succ_pos m) hv_ne
  rw [isPrimitiveIntVec_def] at hv_prim
  rw [hv_prim, Int.natCast_one] at hAv
  refine ⟨A, hA, ?_⟩
  ext i
  induction i using Fin.lastCases with
  | last =>
    have hmod : (A *ᵥ v) (Fin.last m) % 4 = 1 := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
      have hsum4 : (4 : ℤ) ∣ ∑ k : Fin m, A (Fin.last m) k.castSucc * v k.castSucc := by
        refine Finset.dvd_sum fun k _ ↦ ?_
        obtain ⟨a, ha⟩ := hA.even_of_ne (Fin.castSucc_ne_last k).symm
        obtain ⟨b, hb⟩ := hv_even k
        refine ⟨a * b, ?_⟩
        rw [ha, hb]
        ring
      obtain ⟨t, ht⟩ := hsum4
      have hdiag : (A (Fin.last m) (Fin.last m) * v (Fin.last m)) % 4 = 1 := by
        rw [Int.mul_emod, hA.emod_four_diag (Fin.last m), hv_last]
        rfl
      rw [ht, Int.mul_add_emod_self_left, hdiag]
    rcases hAv (Fin.last m) with h1 | hneg1 | h0
    · simp [h1]
    · rw [hneg1] at hmod; omega
    · rw [h0] at hmod; omega
  | cast i' =>
    have hev : Even ((A *ᵥ v) i'.castSucc) := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
      refine Even.add ?_ ?_
      · exact even_sum_univ Finset.univ _ fun k _ ↦ (hv_even k).mul_left _
      · exact (hA.even_of_ne (Fin.castSucc_ne_last i')).mul_right _
    rcases hAv i'.castSucc with h1 | hneg1 | h0
    · rw [h1] at hev; rcases hev with ⟨t, ht⟩; omega
    · rw [hneg1] at hev; rcases hev with ⟨t, ht⟩; omega
    · simp [h0, (Fin.castSucc_ne_last i')]

/-- Given a vector `u` in `ParticlePoint (d' + 1)`, there is an orthogonal involution
matrix `O` sending `u` to `‖u‖` times the last standard basis vector. -/
theorem exists_orthogonal_mulVec_last {d' : ℕ} (u : ParticlePoint (d' + 1)) :
    ∃ O : Matrix (Fin (d' + 1)) (Fin (d' + 1)) ℝ,
      Oᵀ = O ∧ O * O = 1 ∧
      (∀ x : ParticlePoint (d' + 1), ‖WithLp.toLp 2 (O *ᵥ x.ofLp)‖ = ‖x‖) ∧
      O *ᵥ u.ofLp = (‖u‖ • EuclideanSpace.single (Fin.last d') (1 : ℝ)).ofLp := by
  let e : ParticlePoint (d' + 1) := ‖u‖ • EuclideanSpace.single (Fin.last d') (1 : ℝ)
  have he_norm : ‖e‖ = ‖u‖ := by
    have hsingle : ‖EuclideanSpace.single (Fin.last d') (1 : ℝ)‖ = 1 := by
      have hsq : ‖EuclideanSpace.single (Fin.last d') (1 : ℝ)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simp [PiLp.single_apply]
      nlinarith [norm_nonneg (EuclideanSpace.single (Fin.last d') (1 : ℝ))]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg u), hsingle, mul_one]
  by_cases hue : u = e
  · refine ⟨1, Matrix.transpose_one, Matrix.one_mul 1, fun x ↦ by simp, ?_⟩
    conv_lhs => rw [Matrix.one_mulVec, hue]
  · let w : ParticlePoint (d' + 1) := u - e
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr hue
    have hw_norm_ne : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw_ne
    have hw_sq_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_ne_zero hw_norm_ne
    have hdot_self : ∀ a : Fin (d' + 1) → ℝ, a ⬝ᵥ a = ∑ i : Fin (d' + 1), (a i) ^ 2 :=
      fun a ↦ by simp [dotProduct, sq]
    have hw_dot : w.ofLp ⬝ᵥ w.ofLp = ‖w‖ ^ 2 := by
      rw [hdot_self, EuclideanSpace.real_norm_sq_eq]
    let M : Matrix (Fin (d' + 1)) (Fin (d' + 1)) ℝ := Matrix.vecMulVec w.ofLp w.ofLp
    let c : ℝ := 2 / ‖w‖ ^ 2
    let O : Matrix (Fin (d' + 1)) (Fin (d' + 1)) ℝ := 1 - c • M
    have hOT : Oᵀ = O := by
      ext r k
      simp [O, M, Matrix.transpose_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
        eq_comm, mul_comm]
    have hM_mul : M * M = (‖w‖ ^ 2) • M := by
      ext r k
      simp only [M, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul]
      calc
        ∑ l : Fin (d' + 1), (w.ofLp r * w.ofLp l) * (w.ofLp l * w.ofLp k)
            = ∑ l : Fin (d' + 1), (w.ofLp l * w.ofLp l) * (w.ofLp r * w.ofLp k) := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          ring
        _ = (w.ofLp ⬝ᵥ w.ofLp) * (w.ofLp r * w.ofLp k) := by
          rw [← Finset.sum_mul]
          rfl
        _ = ‖w‖ ^ 2 * (w.ofLp r * w.ofLp k) := by rw [hw_dot]
    have hOO : O * O = 1 := by
      have hc : -2 * c + c ^ 2 * ‖w‖ ^ 2 = 0 := by
        dsimp only [c]
        field_simp [hw_sq_pos.ne']
        ring
      have h1 : (c • M) * (1 : Matrix (Fin (d' + 1)) (Fin (d' + 1)) ℝ) = c • M :=
        Matrix.mul_one _
      have h2 : (1 : Matrix (Fin (d' + 1)) (Fin (d' + 1)) ℝ) * (c • M) = c • M :=
        Matrix.one_mul _
      have h3 : (c • M) * (c • M) = (c ^ 2 * ‖w‖ ^ 2) • M := by
        rw [Matrix.smul_mul, mul_smul_comm, hM_mul, smul_smul, smul_smul]
        congr 1
        ring
      have hsub : (1 - c • M) * (1 - c • M) = 1 + (-2 * c + c ^ 2 * ‖w‖ ^ 2) • M := by
        rw [sub_mul, mul_sub, mul_sub, Matrix.one_mul, h1, h2, h3]
        ext r k
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      rw [show O = 1 - c • M from rfl, hsub, hc, zero_smul, add_zero]
    have hOT_O : Oᵀ * O = 1 := by rw [hOT, hOO]
    have hM_mulVec : ∀ x : ParticlePoint (d' + 1), M *ᵥ x.ofLp = (w.ofLp ⬝ᵥ x.ofLp) • w.ofLp :=
      fun x ↦ by
        ext r
        simp only [M, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply,
          smul_eq_mul]
        calc
          ∑ k : Fin (d' + 1), w.ofLp r * w.ofLp k * x.ofLp k
              = w.ofLp r * ∑ k : Fin (d' + 1), w.ofLp k * x.ofLp k := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            ring
          _ = (∑ k : Fin (d' + 1), w.ofLp k * x.ofLp k) * w.ofLp r := mul_comm _ _
    have hwu : 2 * (w.ofLp ⬝ᵥ u.ofLp) = ‖w‖ ^ 2 := by
      have hu_dot : u.ofLp ⬝ᵥ u.ofLp = ‖u‖ ^ 2 := by
        rw [hdot_self, EuclideanSpace.real_norm_sq_eq]
      have he_dot : e.ofLp ⬝ᵥ e.ofLp = ‖u‖ ^ 2 := by
        rw [hdot_self]
        have hsq_e : (∑ i : Fin (d' + 1), (e.ofLp i) ^ 2) = ‖e‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]
        rw [hsq_e, he_norm]
      have hw_exp : w.ofLp ⬝ᵥ w.ofLp =
          u.ofLp ⬝ᵥ u.ofLp - 2 * (u.ofLp ⬝ᵥ e.ofLp) + e.ofLp ⬝ᵥ e.ofLp := by
        have hw' : w.ofLp = u.ofLp - e.ofLp := rfl
        rw [hw', dotProduct_sub, sub_dotProduct, sub_dotProduct, dotProduct_comm e.ofLp u.ofLp]
        ring
      have hwu' : w.ofLp ⬝ᵥ u.ofLp = u.ofLp ⬝ᵥ u.ofLp - u.ofLp ⬝ᵥ e.ofLp := by
        have hw' : w.ofLp = u.ofLp - e.ofLp := rfl
        rw [hw', sub_dotProduct, dotProduct_comm e.ofLp u.ofLp]
      linarith [hw_dot, hu_dot, he_dot, hw_exp, hwu']
    refine ⟨O, hOT, hOO, fun x ↦ norm_toLp_mulVec_of_orth hOT_O x, ?_⟩
    have hcwu : c * (w.ofLp ⬝ᵥ u.ofLp) = 1 := by
      dsimp only [c]
      field_simp [hw_sq_pos.ne']
      exact hwu
    rw [show O *ᵥ u.ofLp = (1 : Matrix (Fin (d' + 1)) (Fin (d' + 1)) ℝ) *ᵥ u.ofLp -
        (c • M) *ᵥ u.ofLp from Matrix.sub_mulVec 1 (c • M) u.ofLp]
    rw [Matrix.one_mulVec, Matrix.smul_mulVec, hM_mulVec, smul_smul, hcwu, one_smul]
    ext r
    change u.ofLp r - (u.ofLp r - e.ofLp r) = e.ofLp r
    ring

/-- Top-left `d' × m` submatrix of a `(d' + 1) × (m + 1)` matrix. -/
def topLeftSubmatrix {α : Type*} {d' m : ℕ} (M : Matrix (Fin (d' + 1)) (Fin (m + 1)) α) :
    Matrix (Fin d') (Fin m) α :=
  Matrix.of fun r k ↦ M r.castSucc k.castSucc

/-- Entrywise evaluation of `topLeftSubmatrix`. -/
@[simp]
theorem topLeftSubmatrix_apply {α : Type*} {d' m : ℕ}
    (M : Matrix (Fin (d' + 1)) (Fin (m + 1)) α) (r : Fin d') (k : Fin m) :
    topLeftSubmatrix M r k = M r.castSucc k.castSucc := by
  unfold topLeftSubmatrix
  rfl

/-- Right multiplication by a good integer matrix preserves the generated additive subgroup
`G(P)`. -/
theorem generatedAddSubgroup_mul_of_isGoodMatrix {d n : ℕ} (P : Matrix (Fin d) (Fin n) ℝ)
    {A : Matrix (Fin n) (Fin n) ℤ} (hA : IsGoodMatrix A) :
    generatedAddSubgroup (P * A.map (Int.cast : ℤ → ℝ)) = generatedAddSubgroup P := by
  ext x
  rw [mem_generatedAddSubgroup_iff, mem_generatedAddSubgroup_iff]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨A *ᵥ v, (evalIntVec_mul P A v).symm⟩
  · rintro ⟨v, rfl⟩
    refine ⟨A.adjugate *ᵥ v, ?_⟩
    rw [evalIntVec_mul, Matrix.mulVec_mulVec, hA.mul_adjugate, Matrix.one_mulVec]

/-- Left multiplication by an orthogonal matrix preserves density of `G(P)`. -/
theorem dense_generatedAddSubgroup_orthogonal_mul {d n : ℕ}
    {O : Matrix (Fin d) (Fin d) ℝ} (hO₁ : Oᵀ * O = 1) (hO₂ : O * Oᵀ = 1)
    (P : Matrix (Fin d) (Fin n) ℝ)
    (hP : Dense (generatedAddSubgroup P : Set (ParticlePoint d))) :
    Dense (generatedAddSubgroup (O * P) : Set (ParticlePoint d)) := by
  let f : ParticlePoint d ≃ₜ ParticlePoint d :=
    { toFun := fun x ↦ WithLp.toLp 2 (O *ᵥ x.ofLp)
      invFun := fun x ↦ WithLp.toLp 2 (Oᵀ *ᵥ x.ofLp)
      left_inv := fun x ↦ by
        ext r
        change (Oᵀ *ᵥ (O *ᵥ x.ofLp)) r = x r
        rw [Matrix.mulVec_mulVec, hO₁, Matrix.one_mulVec]
      right_inv := fun x ↦ by
        ext r
        change (O *ᵥ (Oᵀ *ᵥ x.ofLp)) r = x r
        rw [Matrix.mulVec_mulVec, hO₂, Matrix.one_mulVec]
      continuous_toFun := (PiLp.continuous_toLp 2 _).comp
        (continuous_const.matrix_mulVec (continuous_pi fun r ↦ PiLp.continuous_apply 2 _ r))
      continuous_invFun := (PiLp.continuous_toLp 2 _).comp
        (continuous_const.matrix_mulVec (continuous_pi fun r ↦ PiLp.continuous_apply 2 _ r)) }
  have himg : f '' (generatedAddSubgroup P : Set (ParticlePoint d)) =
      (generatedAddSubgroup (O * P) : Set (ParticlePoint d)) := by
    ext y
    simp only [Set.mem_image, SetLike.mem_coe, mem_generatedAddSubgroup_iff]
    constructor
    · rintro ⟨x, ⟨v, rfl⟩, rfl⟩
      exact ⟨v, (toLp_mulVec_evalIntVec O P v).symm⟩
    · rintro ⟨v, rfl⟩
      exact ⟨evalIntVec P v, ⟨v, rfl⟩, toLp_mulVec_evalIntVec O P v⟩
  rw [← himg, homeomorph_dense_image_iff]
  exact hP

/-- Projecting a matrix `D` whose upper-right column `(Fin.last m)` vanishes in the first `d'`
rows preserves density of the generated additive subgroup onto the top-left `d' × m` submatrix.
-/
theorem dense_generatedAddSubgroup_submatrix {d' m : ℕ}
    (D : Matrix (Fin (d' + 1)) (Fin (m + 1)) ℝ)
    (hD : Dense (generatedAddSubgroup D : Set (ParticlePoint (d' + 1))))
    (hcol : ∀ r : Fin d', D r.castSucc (Fin.last m) = 0) :
    Dense (generatedAddSubgroup (topLeftSubmatrix D) : Set (ParticlePoint d')) := by
  let π : ParticlePoint (d' + 1) → ParticlePoint d' :=
    fun x ↦ WithLp.toLp 2 (fun r : Fin d' ↦ x r.castSucc)
  have hπ_cont : Continuous π :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun r ↦ PiLp.continuous_apply 2 _ r.castSucc)
  rw [dense_iff_inter_open]
  intro U hU hUne
  obtain ⟨y, hyU⟩ := hUne
  let x₀ : ParticlePoint (d' + 1) := WithLp.toLp 2 (Fin.lastCases 0 (fun r ↦ y r))
  have hx₀ : π x₀ = y := by
    ext r
    simp [π, x₀]
  have hpre_open : IsOpen (π ⁻¹' U) := hU.preimage hπ_cont
  have hpre_ne : (π ⁻¹' U).Nonempty := ⟨x₀, by simp [hx₀, hyU]⟩
  obtain ⟨z, hzU, hzmem⟩ := hD.inter_open_nonempty (π ⁻¹' U) hpre_open hpre_ne
  rw [SetLike.mem_coe, mem_generatedAddSubgroup_iff] at hzmem
  obtain ⟨u, rfl⟩ := hzmem
  let u' : Fin m → ℤ := fun k ↦ u k.castSucc
  have hπ_eval : π (evalIntVec D u) = evalIntVec (topLeftSubmatrix D) u' := by
    ext r
    simp only [π, evalIntVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc,
      hcol r, zero_mul, add_zero, topLeftSubmatrix_apply, u']
  refine ⟨evalIntVec (topLeftSubmatrix D) u', ?_, ?_⟩
  · simpa [← hπ_eval] using hzU
  · exact ⟨u', rfl⟩

/-- Multiplying a good matrix `A_inv` by `blockLowerExtend B' y` yields a good matrix whenever
`B'` is good and all coordinates of `y` are even. -/
theorem isGoodMatrix_mul_blockLowerExtend {m : ℕ}
    {A_inv : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ} (hA : IsGoodMatrix A_inv)
    {B' : Matrix (Fin m) (Fin m) ℤ} (hB' : IsGoodMatrix B')
    {y : Fin m → ℤ} (hy : ∀ j : Fin m, Even (y j)) :
    IsGoodMatrix (A_inv * blockLowerExtend B' y) :=
  hA.mul (isGoodMatrix_blockLowerExtend hB' hy)

/-- Given `D = O * P * A.adjugate.map Int.cast` in block form `((P', 0), (wᵀ, ε))` with `ε ≠ 0`
and `goodMatrixOrbit P'` dense, any matrix `X` with zero last column can be approximated
columnwise within `δ > |ε|` by `P * (A.adjugate * B).map Int.cast` for a good matrix `B`. -/
theorem exists_goodMatrix_approx_zero_last_col {d' m : ℕ}
    (P : Matrix (Fin (d' + 1)) (Fin (m + 1)) ℝ)
    (O : Matrix (Fin (d' + 1)) (Fin (d' + 1)) ℝ) (hO : Oᵀ * O = 1)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) (hA : IsGoodMatrix A)
    (hcol : ∀ r : Fin d',
      (O * P * A.adjugate.map (Int.cast : ℤ → ℝ)) r.castSucc (Fin.last m) = 0)
    (hε : (O * P * A.adjugate.map (Int.cast : ℤ → ℝ)) (Fin.last d') (Fin.last m) ≠ 0)
    (hP' : Dense (goodMatrixOrbit
      (topLeftSubmatrix (O * P * A.adjugate.map (Int.cast : ℤ → ℝ)))))
    (X : Matrix (Fin (d' + 1)) (Fin (m + 1)) ℝ)
    (hX : ∀ r : Fin (d' + 1), X r (Fin.last m) = 0)
    {δ : ℝ}
    (hδ : |(O * P * A.adjugate.map (Int.cast : ℤ → ℝ)) (Fin.last d') (Fin.last m)| < δ) :
    ∃ B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ,
      IsGoodMatrix B ∧ IsGoodMatrix (A.adjugate * B) ∧
      (∀ j : Fin (m + 1),
        dist (colPoint ((O * P * A.adjugate.map (Int.cast : ℤ → ℝ)) * B.map Int.cast) j)
          (colPoint (O * X) j) < δ) ∧
      (∀ j : Fin (m + 1),
        dist (colPoint (P * (A.adjugate * B).map Int.cast) j) (colPoint X j) < δ) := by
  let D : Matrix (Fin (d' + 1)) (Fin (m + 1)) ℝ := O * P * A.adjugate.map (Int.cast : ℤ → ℝ)
  let ε : ℝ := D (Fin.last d') (Fin.last m)
  change ∀ r : Fin d', D r.castSucc (Fin.last m) = 0 at hcol
  change ε ≠ 0 at hε
  change Dense (goodMatrixOrbit (topLeftSubmatrix D)) at hP'
  change |ε| < δ at hδ
  have hδ_pos : 0 < δ := lt_of_le_of_lt (abs_nonneg ε) hδ
  have hsq_pos : 0 < δ ^ 2 - |ε| ^ 2 := by
    have hlt : |ε| ^ 2 < δ ^ 2 := sq_lt_sq' (by linarith [abs_nonneg ε]) hδ
    linarith
  let η : ℝ := Real.sqrt (δ ^ 2 - |ε| ^ 2)
  have hη_pos : 0 < η := Real.sqrt_pos.mpr hsq_pos
  have hη_sq : η ^ 2 = δ ^ 2 - |ε| ^ 2 := Real.sq_sqrt hsq_pos.le
  let P' : Matrix (Fin d') (Fin m) ℝ := topLeftSubmatrix D
  let OX_top : Matrix (Fin d') (Fin m) ℝ := topLeftSubmatrix (O * X)
  obtain ⟨B', hB', hB'dist⟩ :=
    (dense_goodMatrixOrbit_iff_forall_col P').mp hP' OX_top hη_pos
  let w : Fin m → ℝ := fun i ↦ D (Fin.last d') i.castSucc
  let target : Fin m → ℝ := fun k ↦
    (O * X) (Fin.last d') k.castSucc - ∑ i : Fin m, w i * ((B' i k : ℤ) : ℝ)
  let z : Fin m → ℤ := fun k ↦ ⌊target k / (2 * ε) + 1 / 2⌋
  let y : Fin m → ℤ := fun k ↦ 2 * z k
  have hy_even : ∀ k : Fin m, Even (y k) := fun k ↦ ⟨z k, by ring⟩
  have hy_err : ∀ k : Fin m, |ε * (y k : ℝ) - target k| ≤ |ε| := by
    intro k
    have hfl1 : (z k : ℝ) ≤ target k / (2 * ε) + 1 / 2 := Int.floor_le _
    have hfl2 : target k / (2 * ε) + 1 / 2 < (z k : ℝ) + 1 := Int.lt_floor_add_one _
    have hz_abs : |(z k : ℝ) - target k / (2 * ε)| ≤ 1 / 2 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hid : ε * (y k : ℝ) - target k = (2 * ε) * ((z k : ℝ) - target k / (2 * ε)) := by
      dsimp only [y]
      push_cast
      field_simp [hε]
    rw [hid, abs_mul]
    have h2e : |2 * ε| = 2 * |ε| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [h2e]
    calc
      2 * |ε| * |(z k : ℝ) - target k / (2 * ε)|
          ≤ 2 * |ε| * (1 / 2) := mul_le_mul_of_nonneg_left hz_abs (by positivity)
      _ = |ε| := by ring
  let B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := blockLowerExtend B' y
  have hB : IsGoodMatrix B := isGoodMatrix_blockLowerExtend hB' hy_even
  have hOX_last : ∀ r : Fin (d' + 1), (O * X) r (Fin.last m) = 0 := fun r ↦ by
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [hX k, mul_zero]
  have hDB_top_cast : ∀ (r : Fin d') (k : Fin m),
      (D * B.map (Int.cast : ℤ → ℝ)) r.castSucc k.castSucc =
        (P' * B'.map (Int.cast : ℤ → ℝ)) r k := by
    intro r k
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.mul_apply]
    simp [B, P', hcol r]
  have hDB_top_last : ∀ r : Fin d',
      (D * B.map (Int.cast : ℤ → ℝ)) r.castSucc (Fin.last m) = 0 := by
    intro r
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    simp [B, hcol r]
  have hDB_last_cast : ∀ k : Fin m,
      (D * B.map (Int.cast : ℤ → ℝ)) (Fin.last d') k.castSucc - (O * X) (Fin.last d') k.castSucc =
        ε * (y k : ℝ) - target k := by
    intro k
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    simp only [Matrix.map_apply, blockLowerExtend_apply_castSucc_castSucc,
      blockLowerExtend_apply_last_castSucc, B, w, ε, target]
    ring
  have hDB_last_last :
      (D * B.map (Int.cast : ℤ → ℝ)) (Fin.last d') (Fin.last m) = ε := by
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    simp [B, ε]
  have hdist_D : ∀ j : Fin (m + 1),
      dist (colPoint (D * B.map (Int.cast : ℤ → ℝ)) j) (colPoint (O * X) j) < δ := by
    intro j
    have hsq : dist (colPoint (D * B.map (Int.cast : ℤ → ℝ)) j) (colPoint (O * X) j) ^ 2 <
        δ ^ 2 := by
      rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
      simp only [PiLp.sub_apply, colPoint_apply]
      rw [Fin.sum_univ_castSucc]
      induction j using Fin.lastCases with
      | last =>
        have htop0 : ∑ r : Fin d',
            ((D * B.map (Int.cast : ℤ → ℝ)) r.castSucc (Fin.last m) -
              (O * X) r.castSucc (Fin.last m)) ^ 2 = 0 := by
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          rw [hDB_top_last r, hOX_last r.castSucc, sub_zero, sq_eq_zero_iff]
        rw [htop0, zero_add, hDB_last_last, hOX_last (Fin.last d'), sub_zero, ← sq_abs]
        exact sq_lt_sq' (by linarith [abs_nonneg ε]) hδ
      | cast k =>
        have htop_sq : ∑ r : Fin d',
            ((D * B.map (Int.cast : ℤ → ℝ)) r.castSucc k.castSucc -
              (O * X) r.castSucc k.castSucc) ^ 2 =
            dist (colPoint (P' * B'.map (Int.cast : ℤ → ℝ)) k) (colPoint OX_top k) ^ 2 := by
          rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [hDB_top_cast r k]
          rfl
        have hnonneg : 0 ≤ dist (colPoint (P' * B'.map (Int.cast : ℤ → ℝ)) k)
            (colPoint OX_top k) := dist_nonneg
        have htop_lt : dist (colPoint (P' * B'.map (Int.cast : ℤ → ℝ)) k)
            (colPoint OX_top k) ^ 2 < η ^ 2 :=
          sq_lt_sq' (by linarith) (hB'dist k)
        have hbot_le : ((D * B.map (Int.cast : ℤ → ℝ)) (Fin.last d') k.castSucc -
            (O * X) (Fin.last d') k.castSucc) ^ 2 ≤ |ε| ^ 2 := by
          rw [hDB_last_cast k, ← sq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg (ε * (y k : ℝ) - target k), hy_err k])
            (hy_err k)
        rw [htop_sq]
        linarith [htop_lt, hbot_le, hη_sq]
    exact lt_of_pow_lt_pow_left₀ 2 hδ_pos.le hsq
  refine ⟨B, hB, hA.adjugate.mul hB, hdist_D, fun j ↦ ?_⟩
  rw [← dist_colPoint_mul_left_of_orth hO (P * (A.adjugate * B).map (Int.cast : ℤ → ℝ)) X j]
  have hmul : O * (P * (A.adjugate * B).map (Int.cast : ℤ → ℝ)) = D * B.map Int.cast := by
    rw [map_intCast_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  rw [hmul]
  exact hdist_D j

/-! ### Proof of the good-matrix orbit density theorem -/

private lemma dense_goodMatrixOrbit_zero_last_col {d' m : ℕ}
    (ih : ∀ {n' : ℕ} (P' : Matrix (Fin d') (Fin n') ℝ),
      Dense (generatedAddSubgroup P' : Set (ParticlePoint d')) → Dense (goodMatrixOrbit P'))
    (P : Matrix (Fin (d' + 1)) (Fin (m + 1)) ℝ)
    (hdense : Dense (generatedAddSubgroup P : Set (ParticlePoint (d' + 1))))
    (X : Matrix (Fin (d' + 1)) (Fin (m + 1)) ℝ)
    (hX : ∀ r : Fin (d' + 1), X r (Fin.last m) = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ, IsGoodMatrix C ∧
      ∀ j : Fin (m + 1), dist (colPoint (P * C.map (Int.cast : ℤ → ℝ)) j) (colPoint X j) < δ := by
  obtain ⟨v, hv_prim, hv_eval_ne, hv_norm, hv_even, hv_last⟩ :=
    exists_primitive_mod4_norm_lt (Nat.succ_pos d') P hdense hδ
  obtain ⟨A, hA, hAv⟩ := exists_goodMatrix_mulVec_single_last v hv_prim hv_even hv_last
  let u : ParticlePoint (d' + 1) := evalIntVec P v
  obtain ⟨O, hOT, hOO, _, hOu⟩ := exists_orthogonal_mulVec_last u
  have hOT_O : Oᵀ * O = 1 := by rw [hOT, hOO]
  have hO_OT : O * Oᵀ = 1 := by rw [hOT, hOO]
  let D : Matrix (Fin (d' + 1)) (Fin (m + 1)) ℝ := O * P * A.adjugate.map (Int.cast : ℤ → ℝ)
  have hAinv_v : A.adjugate *ᵥ Pi.single (Fin.last m) (1 : ℤ) = v := by
    rw [← hAv, Matrix.mulVec_mulVec, hA.adjugate_mul, Matrix.one_mulVec]
  have hD_last_col : colPoint D (Fin.last m) =
      ‖u‖ • EuclideanSpace.single (Fin.last d') (1 : ℝ) := by
    have hD_eq : D = O * (P * A.adjugate.map (Int.cast : ℤ → ℝ)) := Matrix.mul_assoc _ _ _
    rw [hD_eq, colPoint_mul_left, colPoint_mul_int]
    have hcol_v : (fun r ↦ A.adjugate r (Fin.last m)) = v := by
      ext r
      have hr := congrFun hAinv_v r
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hr
    rw [hcol_v]
    ext r
    change (O *ᵥ u.ofLp) r = (‖u‖ • EuclideanSpace.single (Fin.last d') (1 : ℝ)).ofLp r
    rw [hOu]
  have hcol_top : ∀ r : Fin d', D r.castSucc (Fin.last m) = 0 := fun r ↦ by
    have hr := congrArg (fun z : ParticlePoint (d' + 1) ↦ z r.castSucc) hD_last_col
    simpa [colPoint_apply, PiLp.smul_apply, PiLp.single_apply, Fin.castSucc_ne_last r] using hr
  have hε_eq : D (Fin.last d') (Fin.last m) = ‖u‖ := by
    have hr := congrArg (fun z : ParticlePoint (d' + 1) ↦ z (Fin.last d')) hD_last_col
    simpa [colPoint_apply, PiLp.smul_apply, PiLp.single_apply] using hr
  have hε_ne : D (Fin.last d') (Fin.last m) ≠ 0 := by
    rw [hε_eq]
    exact norm_ne_zero_iff.mpr hv_eval_ne
  have hε_lt : |D (Fin.last d') (Fin.last m)| < δ := by
    rw [hε_eq, abs_of_nonneg (norm_nonneg u)]
    exact hv_norm
  have hD_dense : Dense (generatedAddSubgroup D : Set (ParticlePoint (d' + 1))) := by
    have hD_eq : D = O * (P * A.adjugate.map (Int.cast : ℤ → ℝ)) := Matrix.mul_assoc _ _ _
    rw [hD_eq]
    refine dense_generatedAddSubgroup_orthogonal_mul hOT_O hO_OT _ ?_
    rw [generatedAddSubgroup_mul_of_isGoodMatrix P hA.adjugate]
    exact hdense
  have hP'_sub : Dense (generatedAddSubgroup (topLeftSubmatrix D) : Set (ParticlePoint d')) :=
    dense_generatedAddSubgroup_submatrix D hD_dense hcol_top
  have hP'_dense : Dense (goodMatrixOrbit (topLeftSubmatrix D)) := ih (topLeftSubmatrix D) hP'_sub
  obtain ⟨B, _, hAB, _, hdist⟩ := exists_goodMatrix_approx_zero_last_col P O hOT_O A hA
    hcol_top hε_ne hP'_dense X hX hε_lt
  exact ⟨A.adjugate * B, hAB, hdist⟩

private lemma dense_goodMatrixOrbit_succ {d' n : ℕ}
    (ih : ∀ {n' : ℕ} (P' : Matrix (Fin d') (Fin n') ℝ),
      Dense (generatedAddSubgroup P' : Set (ParticlePoint d')) → Dense (goodMatrixOrbit P'))
    (P : Matrix (Fin (d' + 1)) (Fin n) ℝ)
    (hdense : Dense (generatedAddSubgroup P : Set (ParticlePoint (d' + 1)))) :
    Dense (goodMatrixOrbit P) := by
  have hlt : d' + 1 < n := lt_cols_of_dense_generatedAddSubgroup (Nat.succ_pos d') P hdense
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hdm : d' + 1 ≤ m + 1 := Nat.le_of_lt hlt
  have hdm' : d' + 1 ≤ m := Nat.lt_succ_iff.mp hlt
  rw [dense_goodMatrixOrbit_iff_forall_entry]
  intro X ε hε
  let ε₁ : ℝ := ε / 2
  have hε₁_pos : 0 < ε₁ := half_pos hε
  let Y : Matrix (Fin (m + 1)) (Fin (d' + 1)) ℤ := Matrix.of fun i j ↦
    if i.1 = j.1 then 2 * ⌊((1 / ε₁) * X j i) / 2⌋ + 1
    else 2 * ⌊((1 / ε₁) * X j i + 1) / 2⌋
  have hY_diag : ∀ (i : Fin (m + 1)) (j : Fin (d' + 1)), i.1 = j.1 → Odd (Y i j) := by
    intro i j hij
    simp only [Y, Matrix.of_apply, hij, ↓reduceIte]
    exact ⟨⌊((1 / ε₁) * X j i) / 2⌋, by ring⟩
  have hY_below : ∀ (i : Fin (m + 1)) (j : Fin (d' + 1)), j.1 < i.1 → Even (Y i j) := by
    intro i j hij
    have hne : i.1 ≠ j.1 := Nat.ne_of_gt hij
    simp only [Y, Matrix.of_apply, hne, ↓reduceIte]
    exact ⟨⌊((1 / ε₁) * X j i + 1) / 2⌋, by ring⟩
  have hY_bound : ∀ (i : Fin (m + 1)) (j : Fin (d' + 1)),
      |ε₁ * (Y i j : ℝ) - X j i| ≤ ε₁ := by
    intro i j
    let t : ℝ := (1 / ε₁) * X j i
    have hunit : |(Y i j : ℝ) - t| ≤ 1 := by
      by_cases hij : i.1 = j.1 <;> simp only [Y, Matrix.of_apply, hij, ↓reduceIte] <;> push_cast
      · exact abs_le.mpr
          ⟨by linarith [Int.lt_floor_add_one (t / 2)], by linarith [Int.floor_le (t / 2)]⟩
      · exact abs_le.mpr
          ⟨by linarith [Int.lt_floor_add_one ((t + 1) / 2)],
            by linarith [Int.floor_le ((t + 1) / 2)]⟩
    have hid : ε₁ * (Y i j : ℝ) - X j i = ε₁ * ((Y i j : ℝ) - t) := by
      dsimp only [t]; field_simp [hε₁_pos.ne']
    rw [hid, abs_mul, abs_of_pos hε₁_pos]
    exact (mul_le_mul_of_nonneg_left hunit hε₁_pos.le).trans_eq (mul_one ε₁)
  obtain ⟨A₀, hA₀, hA₀Y⟩ := exists_goodMatrix_below_diag_zero hdm Y hY_diag hY_below
  let X₀ : Matrix (Fin (d' + 1)) (Fin (m + 1)) ℝ :=
    ε₁ • ((A₀ * Y)ᵀ).map (Int.cast : ℤ → ℝ)
  have hX₀_last : ∀ r : Fin (d' + 1), X₀ r (Fin.last m) = 0 := fun r ↦ by
    have hrlt : (r : ℕ) < (Fin.last m : ℕ) := lt_of_lt_of_le r.isLt hdm'
    simp only [X₀, Matrix.smul_apply, Matrix.map_apply, Matrix.transpose_apply, smul_eq_mul]
    rw [hA₀Y (Fin.last m) r hrlt]; simp
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := A₀ᵀ.adjugate
  have hM : IsGoodMatrix M := hA₀.transpose.adjugate
  let S : ℝ := 1 + ∑ k : Fin (m + 1), ∑ j : Fin (m + 1), |((M k j : ℤ) : ℝ)|
  have hsum_nn : 0 ≤ ∑ k : Fin (m + 1), ∑ j : Fin (m + 1), |((M k j : ℤ) : ℝ)| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hS_pos : 0 < S := by linarith
  have hM_lt_S : ∀ k j : Fin (m + 1), |((M k j : ℤ) : ℝ)| < S := fun k j ↦ by
    have h1 : |((M k j : ℤ) : ℝ)| ≤ ∑ j' : Fin (m + 1), |((M k j' : ℤ) : ℝ)| :=
      Finset.single_le_sum (f := fun j' ↦ |((M k j' : ℤ) : ℝ)|) (fun j' _ ↦ abs_nonneg _)
        (Finset.mem_univ j)
    have h2 : ∑ j' : Fin (m + 1), |((M k j' : ℤ) : ℝ)| ≤
        ∑ k' : Fin (m + 1), ∑ j' : Fin (m + 1), |((M k' j' : ℤ) : ℝ)| :=
      Finset.single_le_sum (f := fun k' ↦ ∑ j' : Fin (m + 1), |((M k' j' : ℤ) : ℝ)|)
        (fun k' _ ↦ Finset.sum_nonneg fun j' _ ↦ abs_nonneg _) (Finset.mem_univ k)
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  let δ : ℝ := ε₁ / (((m : ℝ) + 1) * S)
  have hδ_pos : 0 < δ := div_pos hε₁_pos (mul_pos hm_pos hS_pos)
  obtain ⟨B, hB, hBdist⟩ := dense_goodMatrixOrbit_zero_last_col ih P hdense X₀ hX₀_last hδ_pos
  refine ⟨B * M, hB.mul hM, fun r j ↦ ?_⟩
  let Q : Matrix (Fin (d' + 1)) (Fin (m + 1)) ℝ := P * B.map (Int.cast : ℤ → ℝ)
  have hQ_entry : ∀ r' k', |Q r' k' - X₀ r' k'| < δ := fun r' k' ↦ by
    have hle : |Q r' k' - X₀ r' k'| ≤ ‖colPoint Q k' - colPoint X₀ k'‖ := by
      simpa [Q, colPoint_apply, PiLp.sub_apply, Real.norm_eq_abs] using
        PiLp.norm_apply_le (colPoint Q k' - colPoint X₀ k') r'
    exact lt_of_le_of_lt hle (by simpa [dist_eq_norm] using hBdist k')
  have hX₀M : X₀ * M.map (Int.cast : ℤ → ℝ) = ε₁ • (Yᵀ).map (Int.cast : ℤ → ℝ) := by
    have hmap : ((A₀ * Y)ᵀ).map (Int.cast : ℤ → ℝ) =
        Yᵀ.map (Int.cast : ℤ → ℝ) * (A₀ᵀ).map (Int.cast : ℤ → ℝ) := by
      rw [Matrix.transpose_mul A₀ Y]; exact map_intCast_mul Yᵀ A₀ᵀ
    dsimp only [X₀]
    rw [hmap, Matrix.smul_mul, Matrix.mul_assoc, ← map_intCast_mul,
      hA₀.transpose.mul_adjugate, map_intCast_one, Matrix.mul_one]
  have hQM_err : |((Q - X₀) * M.map (Int.cast : ℤ → ℝ)) r j| < ε₁ := by
    rw [Matrix.mul_apply]
    calc
      |∑ k : Fin (m + 1), (Q - X₀) r k * ((M k j : ℤ) : ℝ)|
          ≤ ∑ k : Fin (m + 1), |(Q - X₀) r k * ((M k j : ℤ) : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : Fin (m + 1), |Q r k - X₀ r k| * |((M k j : ℤ) : ℝ)| :=
        Finset.sum_congr rfl fun k _ ↦ by rw [abs_mul, Matrix.sub_apply]
      _ < ∑ _k : Fin (m + 1), δ * S :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ ↦ lt_of_le_of_lt
          (mul_le_mul_of_nonneg_left (hM_lt_S k j).le (abs_nonneg _))
          (mul_lt_mul_of_pos_right (hQ_entry r k) hS_pos)
      _ = ε₁ := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        dsimp only [δ]; push_cast; field_simp [hm_pos.ne', hS_pos.ne']
  have hPBM : (P * (B * M).map (Int.cast : ℤ → ℝ)) r j - X r j =
      ((Q - X₀) * M.map (Int.cast : ℤ → ℝ)) r j + (ε₁ * (Y j r : ℝ) - X r j) := by
    have h1 : P * (B * M).map (Int.cast : ℤ → ℝ) = Q * M.map Int.cast := by
      rw [map_intCast_mul, Matrix.mul_assoc]
    have h2 : (Q * M.map (Int.cast : ℤ → ℝ)) r j - (X₀ * M.map (Int.cast : ℤ → ℝ)) r j =
        ((Q - X₀) * M.map (Int.cast : ℤ → ℝ)) r j := by
      simpa [Matrix.sub_apply] using
        congrFun (congrFun (Matrix.sub_mul Q X₀ (M.map (Int.cast : ℤ → ℝ))).symm r) j
    have h3 : (X₀ * M.map (Int.cast : ℤ → ℝ)) r j = ε₁ * (Y j r : ℝ) := by rw [hX₀M]; simp
    rw [h1]; linarith [h2, h3]
  rw [hPBM]
  exact lt_of_le_of_lt (abs_add_le _ _)
    ((add_lt_add_of_lt_of_le hQM_err (hY_bound j r)).trans_eq (add_halves ε))

/-- If `generatedAddSubgroup P` is dense in `ParticlePoint d`, then `goodMatrixOrbit P` is dense
in `Matrix (Fin d) (Fin n) ℝ`. -/
theorem dense_goodMatrixOrbit_of_dense_generatedAddSubgroup {d n : ℕ}
    (P : Matrix (Fin d) (Fin n) ℝ) :
    Dense (generatedAddSubgroup P : Set (ParticlePoint d)) → Dense (goodMatrixOrbit P) := by
  induction d generalizing n with
  | zero =>
    intro _
    have huniv : goodMatrixOrbit P = Set.univ := by
      ext Q
      simp only [Set.mem_univ, iff_true]
      rw [Subsingleton.elim Q P]
      exact self_mem_goodMatrixOrbit P
    rw [huniv]
    exact dense_univ
  | succ d' ih =>
    exact dense_goodMatrixOrbit_succ ih P

/-- If `D` has dense generated subgroup and vanishing top-right column `(Fin.last m)`, then the
good-matrix orbit of its top-left `d' × m` submatrix is dense. -/
theorem dense_goodMatrixOrbit_submatrix {d' m : ℕ}
    (D : Matrix (Fin (d' + 1)) (Fin (m + 1)) ℝ)
    (hD : Dense (generatedAddSubgroup D : Set (ParticlePoint (d' + 1))))
    (hcol : ∀ r : Fin d', D r.castSucc (Fin.last m) = 0) :
    Dense (goodMatrixOrbit (topLeftSubmatrix D)) :=
  dense_goodMatrixOrbit_of_dense_generatedAddSubgroup (topLeftSubmatrix D)
    (dense_generatedAddSubgroup_submatrix D hD hcol)

/-- When `0 < n`, density of `goodMatrixOrbit P` in `Matrix (Fin d) (Fin n) ℝ` implies density
of `generatedAddSubgroup P` in `ParticlePoint d`. -/
theorem dense_generatedAddSubgroup_of_dense_goodMatrixOrbit {d n : ℕ} (hn : 0 < n)
    (P : Matrix (Fin d) (Fin n) ℝ) :
    Dense (goodMatrixOrbit P) → Dense (generatedAddSubgroup P : Set (ParticlePoint d)) := by
  intro hdense
  rw [dense_iff_inter_open]
  intro U hU hUne
  obtain ⟨q, hqU⟩ := hUne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU q hqU
  let Q : Matrix (Fin d) (Fin n) ℝ := Matrix.of fun r _ ↦ q r
  obtain ⟨A, _, hdist⟩ := (dense_goodMatrixOrbit_iff_forall_col P).mp hdense Q hε
  let j₀ : Fin n := ⟨0, hn⟩
  have hcol_q : colPoint Q j₀ = q := by
    ext r
    simp [Q]
  have hmem : colPoint (P * A.map (Int.cast : ℤ → ℝ)) j₀ ∈
      (generatedAddSubgroup P : Set (ParticlePoint d)) := by
    rw [colPoint_mul_int, SetLike.mem_coe, mem_generatedAddSubgroup_iff]
    exact ⟨fun r ↦ A r j₀, rfl⟩
  refine ⟨colPoint (P * A.map (Int.cast : ℤ → ℝ)) j₀, hball ?_, hmem⟩
  rw [Metric.mem_ball, ← hcol_q]
  exact hdist j₀

/-- For any `d : ℕ` and positive `n`, `generatedAddSubgroup P` is dense in `ParticlePoint d` if
and only if `goodMatrixOrbit P` is dense in `Matrix (Fin d) (Fin n) ℝ`. -/
theorem dense_generatedAddSubgroup_iff_dense_goodMatrixOrbit_of_pos_cols {d n : ℕ} (hn : 0 < n)
    (P : Matrix (Fin d) (Fin n) ℝ) :
    Dense (generatedAddSubgroup P : Set (ParticlePoint d)) ↔ Dense (goodMatrixOrbit P) :=
  ⟨dense_goodMatrixOrbit_of_dense_generatedAddSubgroup P,
    dense_generatedAddSubgroup_of_dense_goodMatrixOrbit hn P⟩

/-- For positive integers `d` and `n` and a `d × n` real matrix `P`, the additive subgroup
`generatedAddSubgroup P` is dense in `ParticlePoint d` if and only if `goodMatrixOrbit P` is
dense in `Matrix (Fin d) (Fin n) ℝ`. -/
theorem dense_generatedAddSubgroup_iff_dense_goodMatrixOrbit {d n : ℕ} (hd : 0 < d)
    (hn : 0 < n) (P : Matrix (Fin d) (Fin n) ℝ) :
    Dense (generatedAddSubgroup P : Set (ParticlePoint d)) ↔ Dense (goodMatrixOrbit P) := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  refine ⟨dense_goodMatrixOrbit_succ ?_ P, dense_generatedAddSubgroup_of_dense_goodMatrixOrbit hn P⟩
  intro n' P'
  exact dense_goodMatrixOrbit_of_dense_generatedAddSubgroup P'

end Papers.arxiv_2507_22471
