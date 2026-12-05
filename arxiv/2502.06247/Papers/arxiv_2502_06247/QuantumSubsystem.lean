module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mamoru Shibata, "Advance sharing for
   stabilizer-based quantum secret sharing schemes", arXiv:2502.06247 (v1),
   https://arxiv.org/abs/2502.06247v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumChannel.Tensor
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.Ring

/-!
# Bipartite Quantum Subsystems, Partial-Trace Marginals, and Maximally Entangled States

This module formalizes bipartite subsystem splittings
$(\iota \to F) \simeq (\uparrow J^c \to F) \times (\uparrow J \to F)$, pure-state tensor products
`ketTensor`, rank-one outer products `ketBra`, CPTP coordinate-reindexing and marginal partial-trace
quantum channels (`reindexChannel`, `splitChannel`, `marginalJChannel`, `marginalComplChannel`),
and the maximally entangled Bell state `bellState` together with its maximally mixed partial trace.

## Main declarations

- `Papers.arxiv_2502_06247.subsystemSplit`, `Papers.arxiv_2502_06247.hilbertSplit`,
  `Papers.arxiv_2502_06247.liftBipartiteMatrix`: index and Hilbert-space subsystem splits.
- `Papers.arxiv_2502_06247.ketTensor`, `Papers.arxiv_2502_06247.ketBra`: pure-state tensor
  products, outer products, and partial-trace outer-product identities.
- `Papers.arxiv_2502_06247.reindexChannel`, `Papers.arxiv_2502_06247.splitChannel`,
  `Papers.arxiv_2502_06247.marginalJChannel`,
  `Papers.arxiv_2502_06247.marginalComplChannel`: CPTP reindexing and subsystem marginal channels.
- `Papers.arxiv_2502_06247.bellVector`, `Papers.arxiv_2502_06247.bellState`: maximally
  entangled pair state and its maximally mixed reduced state.

## Source correspondence

- `arXiv.tex` (`arXiv:2502.06247v1`), Sections 1, 2.2, and 4
  (`arXiv.tex:72, 144-169, 189, 253`):
  - Maximally entangled pairs shared before secret generation (`arXiv.tex:72`): `bellVector`,
    `bellState`, `partialTraceRight_bellState`.
  - Subsystem bipartitions between $J$ and $\overline{J}$ (`arXiv.tex:144-169, 189, 253`):
    `subsystemSplit`, `hilbertSplit`, `marginalJChannel`, `marginalComplChannel`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2502_06247

open Complex Matrix QuantumInformation
open scoped BigOperators Kronecker

section BipartiteAlgebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Index equivalence splitting `ι → F` into `(↥Jᶜ → F) × (↥J → F)`. -/
def subsystemSplit (F : Type*) (J : Finset ι) :
    (ι → F) ≃ (↥Jᶜ → F) × (↥J → F) where
  toFun x := (fun j ↦ x j.1, fun j ↦ x j.1)
  invFun y i := if hi : i ∈ J then y.2 ⟨i, hi⟩ else y.1 ⟨i, Finset.mem_compl.mpr hi⟩
  left_inv x := funext fun i ↦ by by_cases hi : i ∈ J <;> simp [hi]
  right_inv y := Prod.ext
    (funext fun j ↦ by simp [Finset.mem_compl.mp j.2])
    (funext fun j ↦ by simp [j.2])

@[simp, grind =]
theorem subsystemSplit_apply_fst (F : Type*) (J : Finset ι) (x : ι → F) (j : ↥Jᶜ) :
    (subsystemSplit F J x).1 j = x j.1 := by rfl

@[simp, grind =]
theorem subsystemSplit_apply_snd (F : Type*) (J : Finset ι) (x : ι → F) (j : ↥J) :
    (subsystemSplit F J x).2 j = x j.1 := by rfl

@[simp]
theorem subsystemSplit_symm_of_mem (F : Type*) (J : Finset ι)
    (y : (↥Jᶜ → F) × (↥J → F)) {i : ι} (hi : i ∈ J) :
    (subsystemSplit F J).symm y i = y.2 ⟨i, hi⟩ := by
  simp [subsystemSplit, hi]

@[simp]
theorem subsystemSplit_symm_of_not_mem (F : Type*) (J : Finset ι)
    (y : (↥Jᶜ → F) × (↥J → F)) {i : ι} (hi : i ∉ J) :
    (subsystemSplit F J).symm y i = y.1 ⟨i, Finset.mem_compl.mpr hi⟩ := by
  simp [subsystemSplit, hi]

/-- Linear isometry equivalence splitting `EuclideanSpace ℂ (ι → F)` along `J`. -/
noncomputable def hilbertSplit (F : Type*) [Fintype F] (J : Finset ι) :
    EuclideanSpace ℂ (ι → F) ≃ₗᵢ[ℂ] EuclideanSpace ℂ ((↥Jᶜ → F) × (↥J → F)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (subsystemSplit F J)

@[simp, grind =]
theorem hilbertSplit_apply (F : Type*) [Fintype F] (J : Finset ι)
    (ψ : EuclideanSpace ℂ (ι → F)) (p : (↥Jᶜ → F) × (↥J → F)) :
    (hilbertSplit F J ψ).ofLp p = ψ.ofLp ((subsystemSplit F J).symm p) := by
  simp [hilbertSplit]

@[simp, grind =]
theorem hilbertSplit_symm_apply (F : Type*) [Fintype F] (J : Finset ι)
    (ψ : EuclideanSpace ℂ ((↥Jᶜ → F) × (↥J → F))) (x : ι → F) :
    ((hilbertSplit F J).symm ψ).ofLp x = ψ.ofLp (subsystemSplit F J x) := by
  simp [hilbertSplit]

/-- Lift a bipartite matrix on `(↥Jᶜ → F) × (↥J → F)` back to `ι → F`. -/
def liftBipartiteMatrix {F R : Type*} (J : Finset ι)
    (A : Matrix ((↥Jᶜ → F) × (↥J → F)) ((↥Jᶜ → F) × (↥J → F)) R) :
    Matrix (ι → F) (ι → F) R :=
  A.submatrix (subsystemSplit F J) (subsystemSplit F J)

theorem liftBipartiteMatrix_def {F R : Type*} (J : Finset ι)
    (A : Matrix ((↥Jᶜ → F) × (↥J → F)) ((↥Jᶜ → F) × (↥J → F)) R) :
    liftBipartiteMatrix J A = A.submatrix (subsystemSplit F J) (subsystemSplit F J) := by rfl

@[simp]
theorem liftBipartiteMatrix_apply {F R : Type*} (J : Finset ι)
    (A : Matrix ((↥Jᶜ → F) × (↥J → F)) ((↥Jᶜ → F) × (↥J → F)) R) (x y : ι → F) :
    liftBipartiteMatrix J A x y = A (subsystemSplit F J x) (subsystemSplit F J y) := by rfl

theorem liftBipartiteMatrix_mul {F R : Type*} [Fintype F] [NonUnitalNonAssocSemiring R]
    (J : Finset ι) (A B : Matrix ((↥Jᶜ → F) × (↥J → F)) ((↥Jᶜ → F) × (↥J → F)) R) :
    liftBipartiteMatrix J A * liftBipartiteMatrix J B = liftBipartiteMatrix J (A * B) := by
  ext x y
  simp only [liftBipartiteMatrix_apply, Matrix.mul_apply]
  exact Equiv.sum_comp (subsystemSplit F J) fun p ↦
    A (subsystemSplit F J x) p * B p (subsystemSplit F J y)

theorem liftBipartiteMatrix_conjTranspose {F R : Type*} [Star R] (J : Finset ι)
    (A : Matrix ((↥Jᶜ → F) × (↥J → F)) ((↥Jᶜ → F) × (↥J → F)) R) :
    (liftBipartiteMatrix J A)ᴴ = liftBipartiteMatrix J Aᴴ := by rfl

theorem liftBipartiteMatrix_submatrix_symm {F R : Type*} (J : Finset ι)
    (A : Matrix ((↥Jᶜ → F) × (↥J → F)) ((↥Jᶜ → F) × (↥J → F)) R) :
    (liftBipartiteMatrix J A).submatrix
        (subsystemSplit F J).symm (subsystemSplit F J).symm = A := by
  ext p q; simp

theorem submatrix_symm_liftBipartiteMatrix {F R : Type*} (J : Finset ι)
    (M : Matrix (ι → F) (ι → F) R) :
    liftBipartiteMatrix J
        (M.submatrix (subsystemSplit F J).symm (subsystemSplit F J).symm) = M := by
  ext x y; simp

theorem trace_liftBipartiteMatrix {F R : Type*} [Fintype F] [AddCommMonoid R] (J : Finset ι)
    (A : Matrix ((↥Jᶜ → F) × (↥J → F)) ((↥Jᶜ → F) × (↥J → F)) R) :
    (liftBipartiteMatrix J A).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, liftBipartiteMatrix_apply]
  exact Equiv.sum_comp (subsystemSplit F J) fun p ↦ A p p

end BipartiteAlgebra

section KetTensorOuter

/-- Tensor product of two state vectors in finite-dimensional `EuclideanSpace ℂ`. -/
def ketTensor {m n : Type*}
    (u : EuclideanSpace ℂ m) (v : EuclideanSpace ℂ n) : EuclideanSpace ℂ (m × n) :=
  WithLp.toLp 2 (fun p ↦ u.ofLp p.1 * v.ofLp p.2)

@[simp, grind =]
theorem ketTensor_apply {m n : Type*}
    (u : EuclideanSpace ℂ m) (v : EuclideanSpace ℂ n) (i : m) (j : n) :
    (ketTensor u v).ofLp (i, j) = u.ofLp i * v.ofLp j := by rfl

theorem ketTensor_add_left {m n : Type*}
    (u₁ u₂ : EuclideanSpace ℂ m) (v : EuclideanSpace ℂ n) :
    ketTensor (u₁ + u₂) v = ketTensor u₁ v + ketTensor u₂ v := by
  ext ⟨i, j⟩; simp [add_mul]

theorem ketTensor_add_right {m n : Type*}
    (u : EuclideanSpace ℂ m) (v₁ v₂ : EuclideanSpace ℂ n) :
    ketTensor u (v₁ + v₂) = ketTensor u v₁ + ketTensor u v₂ := by
  ext ⟨i, j⟩; simp [mul_add]

theorem ketTensor_smul_left {m n : Type*} (c : ℂ)
    (u : EuclideanSpace ℂ m) (v : EuclideanSpace ℂ n) :
    ketTensor (c • u) v = c • ketTensor u v := by
  ext ⟨i, j⟩; simp [mul_assoc]

theorem ketTensor_smul_right {m n : Type*} (c : ℂ)
    (u : EuclideanSpace ℂ m) (v : EuclideanSpace ℂ n) :
    ketTensor u (c • v) = c • ketTensor u v := by
  ext ⟨i, j⟩; simp [mul_left_comm]

theorem inner_ketTensor {m n : Type*} [Fintype m] [Fintype n]
    (u₁ u₂ : EuclideanSpace ℂ m) (v₁ v₂ : EuclideanSpace ℂ n) :
    @inner ℂ _ _ (ketTensor u₁ v₁) (ketTensor u₂ v₂) =
      @inner ℂ _ _ u₁ u₂ * @inner ℂ _ _ v₁ v₂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, ketTensor_apply, starRingEnd_apply, star_mul,
    Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem toEuclideanLin_kronecker_ketTensor {m₁ n₁ m₂ n₂ : Type*}
    [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂]
    (A : Matrix m₁ n₁ ℂ) (B : Matrix m₂ n₂ ℂ)
    (u : EuclideanSpace ℂ n₁) (v : EuclideanSpace ℂ n₂) :
    Matrix.toEuclideanLin (A ⊗ₖ B) (ketTensor u v) =
      ketTensor (Matrix.toEuclideanLin A u) (Matrix.toEuclideanLin B v) := by
  ext ⟨i₁, i₂⟩
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.kronecker_apply,
    ketTensor_apply, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
  ring

/-- Rank-one outer product `|u⟩⟨v|` as a complex matrix. -/
def ketBra {m n : Type*} (u : EuclideanSpace ℂ m) (v : EuclideanSpace ℂ n) : Matrix m n ℂ :=
  Matrix.of fun i j ↦ u.ofLp i * star (v.ofLp j)

@[simp, grind =]
theorem ketBra_apply {m n : Type*} (u : EuclideanSpace ℂ m) (v : EuclideanSpace ℂ n)
    (i : m) (j : n) : ketBra u v i j = u.ofLp i * star (v.ofLp j) := by
  rw [ketBra]
  rfl

theorem ketBra_self_eq_pureState {m : Type*} (u : EuclideanSpace ℂ m) :
    CStarMatrix.ofMatrix (ketBra u u) = CStarMatrix.pureState u.ofLp := by
  rw [ketBra, CStarMatrix.pureState_def]

theorem ketBra_conjTranspose {m n : Type*} (u : EuclideanSpace ℂ m) (v : EuclideanSpace ℂ n) :
    (ketBra u v)ᴴ = ketBra v u := by
  ext i j; simp [ketBra_apply, mul_comm]

theorem trace_mul_ketBra {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℂ) (u v : EuclideanSpace ℂ m) :
    (A * ketBra u v).trace = @inner ℂ _ _ v (Matrix.toEuclideanLin A u) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, ketBra_apply,
    PiLp.inner_apply, RCLike.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    starRingEnd_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem partialTraceRight_ketBra_ketTensor {m n : Type*} [Fintype n]
    (u₁ u₂ : EuclideanSpace ℂ m) (v₁ v₂ : EuclideanSpace ℂ n) :
    Matrix.partialTraceRight (ketBra (ketTensor u₁ v₁) (ketTensor u₂ v₂)) =
      @inner ℂ _ _ v₂ v₁ • ketBra u₁ u₂ := by
  ext i j
  simp only [Matrix.partialTraceRight_apply, ketBra_apply, ketTensor_apply, Matrix.smul_apply,
    smul_eq_mul, star_mul, PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

theorem partialTraceLeft_ketBra_ketTensor {m n : Type*} [Fintype m]
    (u₁ u₂ : EuclideanSpace ℂ m) (v₁ v₂ : EuclideanSpace ℂ n) :
    Matrix.partialTraceLeft (ketBra (ketTensor u₁ v₁) (ketTensor u₂ v₂)) =
      @inner ℂ _ _ u₂ u₁ • ketBra v₁ v₂ := by
  ext i j
  simp only [Matrix.partialTraceLeft_apply, ketBra_apply, ketTensor_apply, Matrix.smul_apply,
    smul_eq_mul, star_mul, PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

theorem toEuclideanLin_conjTranspose_inner {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℂ) (u v : EuclideanSpace ℂ m) :
    @inner ℂ _ _ (Matrix.toEuclideanLin A u) v =
      @inner ℂ _ _ u (Matrix.toEuclideanLin Aᴴ v) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.conjTranspose_apply, starRingEnd_apply, star_sum, star_mul, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

end KetTensorOuter

section ReindexAndMarginals

private def permUnitary {α β : Type*} [DecidableEq β] (e : α ≃ β) : CStarMatrix β α ℂ :=
  CStarMatrix.ofMatrix (Matrix.of fun b a ↦ if e a = b then (1 : ℂ) else 0)

private lemma permUnitary_conjTranspose_mul_self {α β : Type*} [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) :
    (permUnitary e).conjTranspose * permUnitary e = 1 := by
  ext a₁ a₂
  simp only [permUnitary, CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply,
    CStarMatrix.ofMatrix_apply, Matrix.of_apply, CStarMatrix.one_apply]
  rw [Finset.sum_eq_single (e a₁)]
  · by_cases h : a₁ = a₂
    · subst h; simp
    · have hne : e a₂ ≠ e a₁ := fun heq ↦ h (e.injective heq.symm)
      simp [h, hne]
  · intro b _ hb; simp [hb.symm]
  · intro h; exact absurd (Finset.mem_univ (e a₁)) h

private lemma permUnitary_conj_eq_submatrix {α β : Type*} [Fintype α]
    [DecidableEq β] (e : α ≃ β) (X : CStarMatrix α α ℂ) :
    permUnitary e * X * (permUnitary e).conjTranspose =
      CStarMatrix.ofMatrix ((CStarMatrix.ofMatrix.symm X).submatrix e.symm e.symm) := by
  ext b₁ b₂
  have hL (a : α) : (permUnitary e * X) b₁ a = X (e.symm b₁) a := by
    rw [CStarMatrix.mul_apply, Finset.sum_eq_single (e.symm b₁)]
    · change (if e (e.symm b₁) = b₁ then (1 : ℂ) else 0) * X (e.symm b₁) a = _
      simp
    · intro r _ hr
      have hne : e r ≠ b₁ := fun heq ↦ hr (e.symm_apply_eq.mpr heq.symm).symm
      change (if e r = b₁ then (1 : ℂ) else 0) * X r a = 0
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [CStarMatrix.mul_apply]
  simp_rw [hL, CStarMatrix.conjTranspose_apply]
  rw [Finset.sum_eq_single (e.symm b₂)]
  · change X (e.symm b₁) (e.symm b₂) * star (if e (e.symm b₂) = b₂ then (1 : ℂ) else 0) = _
    simp
  · intro r _ hr
    have hne : e r ≠ b₂ := fun heq ↦ hr (e.symm_apply_eq.mpr heq.symm).symm
    change X (e.symm b₁) r * star (if e r = b₂ then (1 : ℂ) else 0) = 0
    simp [hne]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Quantum channel reindexing density matrices along a finite bijection `e : α ≃ β`. -/
noncomputable def reindexChannel {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) : QuantumChannel α β :=
  QuantumChannel.ofSchrodingerKraus (fun _ : Unit ↦ permUnitary e) (by
    rw [Fintype.sum_unique, permUnitary_conjTranspose_mul_self])

@[simp, grind =]
theorem reindexChannel_apply {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (X : CStarMatrix α α ℂ) :
    reindexChannel e X =
      CStarMatrix.ofMatrix ((CStarMatrix.ofMatrix.symm X).submatrix e.symm e.symm) := by
  change (∑ _ : Unit, permUnitary e * X * (permUnitary e).conjTranspose) = _
  rw [Fintype.sum_unique, permUnitary_conj_eq_submatrix]

@[simp]
theorem reindexChannel_comp_symm {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) :
    (reindexChannel e.symm).comp (reindexChannel e) = QuantumChannel.id α := by
  refine QuantumChannel.ext fun X ↦ ?_
  ext a₁ a₂; simp

@[simp]
theorem reindexChannel_symm_comp {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) :
    (reindexChannel e).comp (reindexChannel e.symm) = QuantumChannel.id β := by
  refine QuantumChannel.ext fun X ↦ ?_
  ext b₁ b₂; simp

/-- Quantum channel splitting `ι → ZMod p` into `(↥Jᶜ → ZMod p) × (↥J → ZMod p)`. -/
noncomputable def splitChannel {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : Finset ι) :
    QuantumChannel (ι → ZMod p) ((↥Jᶜ → ZMod p) × (↥J → ZMod p)) :=
  reindexChannel (subsystemSplit (ZMod p) J)

theorem splitChannel_def {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : Finset ι) :
    splitChannel (p := p) J = reindexChannel (subsystemSplit (ZMod p) J) := by
  rfl

@[simp]
theorem splitChannel_apply {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : Finset ι) (X : CStarMatrix (ι → ZMod p) (ι → ZMod p) ℂ) :
    splitChannel J X = CStarMatrix.ofMatrix ((CStarMatrix.ofMatrix.symm X).submatrix
      (subsystemSplit (ZMod p) J).symm (subsystemSplit (ZMod p) J).symm) := by
  rw [splitChannel_def, reindexChannel_apply]

/-- Marginal channel tracing out `Jᶜ` to retain shares in `J`. -/
noncomputable def marginalJChannel {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : Finset ι) :
    QuantumChannel (ι → ZMod p) (↥J → ZMod p) :=
  (QuantumChannel.partialTraceLeft (↥Jᶜ → ZMod p) (↥J → ZMod p)).comp (splitChannel J)

theorem marginalJChannel_def {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : Finset ι) :
    marginalJChannel (p := p) J =
      (QuantumChannel.partialTraceLeft (↥Jᶜ → ZMod p) (↥J → ZMod p)).comp (splitChannel J) := by
  rfl

/-- Marginal channel tracing out `J` to retain shares in `Jᶜ`. -/
noncomputable def marginalComplChannel {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (J : Finset ι) :
    QuantumChannel (ι → ZMod p) (↥Jᶜ → ZMod p) :=
  (QuantumChannel.partialTraceRight (↥Jᶜ → ZMod p) (↥J → ZMod p)).comp (splitChannel J)

theorem marginalComplChannel_def {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (J : Finset ι) :
    marginalComplChannel (p := p) J =
      (QuantumChannel.partialTraceRight (↥Jᶜ → ZMod p) (↥J → ZMod p)).comp (splitChannel J) := by
  rfl

@[simp]
theorem marginalJChannel_apply {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : Finset ι) (X : CStarMatrix (ι → ZMod p) (ι → ZMod p) ℂ) :
    marginalJChannel J X = CStarMatrix.ofMatrix (Matrix.partialTraceLeft
      ((CStarMatrix.ofMatrix.symm X).submatrix
        (subsystemSplit (ZMod p) J).symm (subsystemSplit (ZMod p) J).symm)) := by
  rw [marginalJChannel, QuantumChannel.comp_apply, QuantumChannel.partialTraceLeft_apply,
    CStarMatrix.partialTraceLeftCP_def, splitChannel, reindexChannel_apply]
  rfl

@[simp]
theorem marginalComplChannel_apply {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (J : Finset ι) (X : CStarMatrix (ι → ZMod p) (ι → ZMod p) ℂ) :
    marginalComplChannel J X = CStarMatrix.ofMatrix (Matrix.partialTraceRight
      ((CStarMatrix.ofMatrix.symm X).submatrix
        (subsystemSplit (ZMod p) J).symm (subsystemSplit (ZMod p) J).symm)) := by
  rw [marginalComplChannel, QuantumChannel.comp_apply, QuantumChannel.partialTraceRight_apply,
    CStarMatrix.partialTraceRightCP_def, splitChannel, reindexChannel_apply]
  rfl

end ReindexAndMarginals

section BellStates

/-- Maximally entangled Bell state vector `(p^|κ|)^(-1/2) ∑_x |x⟩|x⟩`. -/
noncomputable def bellVector (p : ℕ) (κ : Type*) [Fintype κ] :
    EuclideanSpace ℂ ((κ → ZMod p) × (κ → ZMod p)) :=
  WithLp.toLp 2 fun xy ↦
    if xy.1 = xy.2 then ((Real.sqrt ((p ^ Fintype.card κ : ℕ) : ℝ) : ℂ)⁻¹) else 0

@[simp, grind =]
theorem bellVector_apply {p : ℕ} {κ : Type*} [Fintype κ]
    (x y : κ → ZMod p) :
    (bellVector p κ).ofLp (x, y) =
      if x = y then ((Real.sqrt ((p ^ Fintype.card κ : ℕ) : ℝ) : ℂ)⁻¹) else 0 := by
  rw [bellVector]

/-- Maximally entangled Bell density matrix on `(κ → ZMod p) × (κ → ZMod p)`. -/
noncomputable def bellState (p : ℕ) (κ : Type*) [Fintype κ] :
    CStarMatrix ((κ → ZMod p) × (κ → ZMod p)) ((κ → ZMod p) × (κ → ZMod p)) ℂ :=
  CStarMatrix.pureState (bellVector p κ).ofLp

theorem isDensityMatrix_bellState (p : ℕ) [Fact p.Prime] (κ : Type*) [Fintype κ]
    [DecidableEq κ] :
    CStarMatrix.IsDensityMatrix (bellState p κ) := by
  refine CStarMatrix.isDensityMatrix_pureState ?_
  let d : ℕ := p ^ Fintype.card κ
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (pow_pos (Fact.out : p.Prime).pos _)
  have hterm : ((Real.sqrt (d : ℝ) : ℂ)⁻¹) * star ((Real.sqrt (d : ℝ) : ℂ)⁻¹) = (d : ℂ)⁻¹ := by
    have hstar : star ((Real.sqrt (d : ℝ) : ℂ)⁻¹) = (Real.sqrt (d : ℝ) : ℂ)⁻¹ := by
      rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
    have hsq : (Real.sqrt (d : ℝ) : ℂ) * (Real.sqrt (d : ℝ) : ℂ) = (d : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hd_pos.le
    rw [hstar, ← mul_inv, hsq]
  rw [Fintype.sum_prod_type]
  have hrow : ∀ x : κ → ZMod p,
      ∑ y : κ → ZMod p, (bellVector p κ).ofLp (x, y) * star ((bellVector p κ).ofLp (x, y)) =
        (d : ℂ)⁻¹ := fun x ↦ by
    rw [Finset.sum_eq_single x]
    · simpa [bellVector_apply, d] using hterm
    · intro y _ hy; simp [bellVector_apply, hy.symm]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card p,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_eq_mul]
  have hd_ne : (d : ℂ) ≠ 0 := by exact_mod_cast hd_pos.ne'
  exact mul_inv_cancel₀ hd_ne

theorem partialTraceRight_bellState (p : ℕ) [Fact p.Prime] (κ : Type*) [Fintype κ]
    [DecidableEq κ] :
    CStarMatrix.partialTraceRightCP (κ → ZMod p) (κ → ZMod p) (bellState p κ) =
      (((p ^ Fintype.card κ : ℕ) : ℂ)⁻¹ • 1) := by
  let d : ℕ := p ^ Fintype.card κ
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (pow_pos (Fact.out : p.Prime).pos _)
  have hterm : ((Real.sqrt (d : ℝ) : ℂ)⁻¹) * star ((Real.sqrt (d : ℝ) : ℂ)⁻¹) = (d : ℂ)⁻¹ := by
    have hstar : star ((Real.sqrt (d : ℝ) : ℂ)⁻¹) = (Real.sqrt (d : ℝ) : ℂ)⁻¹ := by
      rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
    have hsq : (Real.sqrt (d : ℝ) : ℂ) * (Real.sqrt (d : ℝ) : ℂ) = (d : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hd_pos.le
    rw [hstar, ← mul_inv, hsq]
  ext x y
  simp only [CStarMatrix.partialTraceRightCP_apply, bellState, CStarMatrix.pureState_apply,
    bellVector_apply, CStarMatrix.smul_apply, CStarMatrix.one_apply, smul_eq_mul]
  by_cases hxy : x = y
  · subst hxy
    rw [Finset.sum_eq_single x]
    · simpa [d] using hterm
    · intro z _ hz; simp [hz.symm]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  · simp only [hxy, ↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    by_cases hxz : x = z <;> by_cases hyz : y = z
    · exact (hxy (hxz.trans hyz.symm)).elim
    · simp [hxz, hyz]
    · simp [hxz, hyz]
    · simp [hxz]

end BellStates

end Papers.arxiv_2502_06247
