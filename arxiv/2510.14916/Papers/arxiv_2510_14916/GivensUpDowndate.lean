module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip Bělík, Jesse Chan, Akil Narayan,
   "Efficient and Robust Carathéodory-Steinitz Pruning of Positive Discrete Measures",
   arXiv:2510.14916 (v3), https://arxiv.org/abs/2510.14916v3. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import Papers.arxiv_2510_14916.DiscreteMeasures

/-!
# Givens QR Row Downdates, Updates, and Cokernel Vector Extraction

This module formalizes full rectangular QR factorizations over $\mathbb{R}$, extraction of unit
cokernel vectors (nullspace vectors of $\mathbf{A}^T$) from trailing orthogonal columns, zero
extension of sketched row-subset cokernel vectors, and the $\mathcal{O}(N^2)$ planar Givens
rotation row-downdate and row-update algorithms for streaming Carathéodory–Steinitz pruning,
following Section 3 and Supplementary Section 3 of `arXiv:2510.14916` under standard Lean axioms.

## Main declarations

* `IsFullQRFactorization`, `exists_isFullQRFactorization`: full rectangular QR factorization
  $\mathbf{A} = \mathbf{Q}\mathbf{R}$ with $\mathbf{Q} \in \mathrm{O}(S)$ and upper-trapezoidal
  $\mathbf{R}$.
* `qrCokernelVec`, `qrCokernelVec_mem_ker_transpose`, `qrTrailingBlock`,
  `qrTrailingBlock_mem_ker_transpose`: extraction of unit cokernel vectors in
  $\ker(\mathbf{A}^T)$ from trailing columns of $\mathbf{Q}$.
* `zeroExtendSubvec`, `zeroExtendSubvec_mem_ker_transpose`: zero-extension of a nonzero cokernel
  vector of a sketched submatrix $\mathbf{V}_{S*}$ to a nonzero vector in $\ker(\mathbf{V}^T)$.
* `IsPlanarGivensRotation`, `givensRowDowndate`, `givensDowndateRotations`,
  `givensRowDowndate_spec`: two-sweep Givens row downdate zeroing off-diagonal entries of row and
  column `jRem` of $\mathbf{Q}$ via $S - 1$ planar Givens rotations and inducing a full QR
  factorization on the row-deleted submatrix.
* `givensRowReplaceQR`, `givensRowUpDowndate`, `givensUpDowndateRotations`,
  `givensRowUpDowndate_spec`: Givens row replacement and Supplementary Algorithm S1 producing a
  full QR factorization and unit cokernel vector of the row-updated matrix using
  $(N + k - 1) + N = 2N + k - 1$ planar Givens rotations.

## Source correspondence

* `contents.tex` (`arXiv:2510.14916`):
  - Section `\label{sec:csp-algorithms}` (lines 188–200): `IsFullQRFactorization`,
    `exists_isFullQRFactorization`, `qrCokernelVec`, `qrCokernelVec_mem_ker_transpose`,
    `qrTrailingBlock`, `zeroExtendSubvec`, `zeroExtendSubvec_mem_ker_transpose`.
  - Section `\label{ssec:gscsp}`, `\eqref{eq:qr-downdate}` (lines 225–263):
    `givensRowDowndate`, `givensDowndateRotations_spec`, `givensRowDowndate_spec`.
  - Section `\label{ssec:gscsp}`, `\eqref{eq:qr-update}` (lines 265–296):
    `givensRowReplaceQR`, `givensRowReplaceQR_spec`, `givensUpdateRotations_spec`.
* `supp_content.tex` (`arXiv:2510.14916`):
  - Section `\label{sec:gud}`, Algorithm `\label{alg:gud}` (lines 20–56):
    `givensRowUpDowndate`, `givensUpDowndateRotations`, `givensRowUpDowndate_spec`,
    `givensRowUpDowndate_zeroExtend_mem_ker_transpose`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2510_14916

/-! ### 1. Full QR Factorization, Cokernel Extraction, and Sketched Zero-Extension -/

section FullQRAndCokernel

private lemma star_real_matrix_eq_transpose {S : ℕ} (M : Matrix (Fin S) (Fin S) ℝ) :
    star M = Mᵀ := by
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]

private lemma transpose_mul_self_of_mem_unitaryGroup {S : ℕ} {Q : Matrix (Fin S) (Fin S) ℝ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin S) ℝ) : Qᵀ * Q = 1 := by
  have h := Matrix.mem_unitaryGroup_iff'.mp hQ
  rwa [star_real_matrix_eq_transpose] at h

private lemma mul_transpose_self_of_mem_unitaryGroup {S : ℕ} {Q : Matrix (Fin S) (Fin S) ℝ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin S) ℝ) : Q * Qᵀ = 1 := by
  have h := Matrix.mem_unitaryGroup_iff.mp hQ
  rwa [star_real_matrix_eq_transpose] at h

private lemma transpose_mem_unitaryGroup {S : ℕ} {Q : Matrix (Fin S) (Fin S) ℝ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin S) ℝ) : Qᵀ ∈ Matrix.unitaryGroup (Fin S) ℝ := by
  rw [Matrix.mem_unitaryGroup_iff, star_real_matrix_eq_transpose, Matrix.transpose_transpose]
  exact transpose_mul_self_of_mem_unitaryGroup hQ

/-- Full rectangular QR factorization $\mathbf{A} = \mathbf{Q}\mathbf{R}$ of a real
$S \times N$ matrix $\mathbf{A}$, where $\mathbf{Q} \in \mathrm{O}(S)$ is orthogonal and
$\mathbf{R} \in \mathbb{R}^{S \times N}$ is upper trapezoidal. -/
def IsFullQRFactorization {S N : ℕ} (A : Matrix (Fin S) (Fin N) ℝ)
    (Q : Matrix (Fin S) (Fin S) ℝ) (R : Matrix (Fin S) (Fin N) ℝ) : Prop :=
  Q ∈ Matrix.unitaryGroup (Fin S) ℝ ∧ R.IsUpperTrapezoidal ∧ A = Q * R

/-- Definitional unfolding of `IsFullQRFactorization`. -/
theorem isFullQRFactorization_def {S N : ℕ} (A : Matrix (Fin S) (Fin N) ℝ)
    (Q : Matrix (Fin S) (Fin S) ℝ) (R : Matrix (Fin S) (Fin N) ℝ) :
    IsFullQRFactorization A Q R ↔
      Q ∈ Matrix.unitaryGroup (Fin S) ℝ ∧ R.IsUpperTrapezoidal ∧ A = Q * R := by
  rfl

@[simp, grind =]
theorem isFullQRFactorization_iff {S N : ℕ} {A : Matrix (Fin S) (Fin N) ℝ}
    {Q : Matrix (Fin S) (Fin S) ℝ} {R : Matrix (Fin S) (Fin N) ℝ} :
    IsFullQRFactorization A Q R ↔
      Q ∈ Matrix.unitaryGroup (Fin S) ℝ ∧ R.IsUpperTrapezoidal ∧ A = Q * R := by
  rfl

/-- Every real rectangular matrix admits a full QR factorization. -/
theorem exists_isFullQRFactorization {S N : ℕ} (A : Matrix (Fin S) (Fin N) ℝ) :
    ∃ (Q : Matrix (Fin S) (Fin S) ℝ) (R : Matrix (Fin S) (Fin N) ℝ),
      IsFullQRFactorization A Q R := by
  obtain ⟨Q, hQ, R, hR, _, hA⟩ := Matrix.exists_qr_factorization A
  exact ⟨Q, R, hQ, hR, hA⟩

/-- Column `q` of the orthogonal factor $\mathbf{Q}$, used to extract unit cokernel vectors when
$N \leq q$. -/
def qrCokernelVec {S : ℕ} (Q : Matrix (Fin S) (Fin S) ℝ) (q : Fin S) : Fin S → ℝ :=
  fun i ↦ Q i q

/-- Definitional unfolding of `qrCokernelVec`. -/
theorem qrCokernelVec_def {S : ℕ} (Q : Matrix (Fin S) (Fin S) ℝ) (q : Fin S) :
    qrCokernelVec Q q = fun i ↦ Q i q := by
  rfl

@[simp, grind =]
theorem qrCokernelVec_apply {S : ℕ} (Q : Matrix (Fin S) (Fin S) ℝ) (q i : Fin S) :
    qrCokernelVec Q q i = Q i q := by
  rfl

/-- Any column `q` of $\mathbf{Q}$ with $N \leq q$ in a full QR factorization
$\mathbf{A} = \mathbf{Q}\mathbf{R}$ lies in $\ker(\mathbf{A}^T)$, has unit $\ell_2$ norm squared,
and is nonzero (`contents.tex:190-192`). -/
theorem qrCokernelVec_mem_ker_transpose {S N : ℕ} {A : Matrix (Fin S) (Fin N) ℝ}
    {Q : Matrix (Fin S) (Fin S) ℝ} {R : Matrix (Fin S) (Fin N) ℝ}
    (hQR : IsFullQRFactorization A Q R) {q : Fin S} (hq : N ≤ (q : ℕ)) :
    Aᵀ *ᵥ qrCokernelVec Q q = 0 ∧
      (∑ i : Fin S, qrCokernelVec Q q i ^ 2) = 1 ∧ qrCokernelVec Q q ≠ 0 := by
  rcases isFullQRFactorization_iff.mp hQR with ⟨hQ, hR, hA⟩
  have hQtQ := transpose_mul_self_of_mem_unitaryGroup hQ
  have hnorm : (∑ i : Fin S, qrCokernelVec Q q i ^ 2) = 1 := by
    have hqq : (Qᵀ * Q) q q = (1 : Matrix (Fin S) (Fin S) ℝ) q q := by rw [hQtQ]
    simpa [Matrix.mul_apply, sq] using hqq
  have hne : qrCokernelVec Q q ≠ 0 := fun h0 ↦ by
    have hsum0 : (∑ i : Fin S, qrCokernelVec Q q i ^ 2) = 0 := by rw [h0]; simp
    linarith
  refine ⟨?_, hnorm, hne⟩
  have hQt_vec : Qᵀ *ᵥ qrCokernelVec Q q = Pi.single q 1 := by
    ext r
    have hrq : (Qᵀ * Q) r q = (1 : Matrix (Fin S) (Fin S) ℝ) r q := by rw [hQtQ]
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply,
      eq_comm] using hrq
  rw [hA, Matrix.transpose_mul, ← Matrix.mulVec_mulVec, hQt_vec]
  ext j
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.transpose_apply]
  rw [Finset.sum_eq_single q]
  · simp [Matrix.isUpperTrapezoidal_iff.mp hR q j (lt_of_lt_of_le j.isLt hq)]
  · intro r _ hrq; simp [Pi.single_eq_of_ne hrq]
  · intro hm; exact False.elim (hm (Finset.mem_univ q))

/-- Trailing $k$-column block $\mathbf{Q}_2 \in \mathbb{R}^{(N+k) \times k}$ of an orthogonal
factor $\mathbf{Q} \in \mathrm{O}(N + k)$ (`contents.tex:190`). -/
def qrTrailingBlock {N k : ℕ} (Q : Matrix (Fin (N + k)) (Fin (N + k)) ℝ) :
    Matrix (Fin (N + k)) (Fin k) ℝ :=
  Q.submatrix id (Fin.natAdd N)

/-- Definitional unfolding of `qrTrailingBlock`. -/
theorem qrTrailingBlock_def {N k : ℕ} (Q : Matrix (Fin (N + k)) (Fin (N + k)) ℝ) :
    qrTrailingBlock Q = Q.submatrix id (Fin.natAdd N) := by
  rfl

@[simp, grind =]
theorem qrTrailingBlock_apply {N k : ℕ} (Q : Matrix (Fin (N + k)) (Fin (N + k)) ℝ)
    (i : Fin (N + k)) (j : Fin k) :
    qrTrailingBlock Q i j = Q i (Fin.natAdd N j) := by
  rfl

/-- In a full QR factorization on `Fin (N + k) × Fin N`, `qrTrailingBlock Q` has orthonormal
columns, and every nontrivial vector in its range is a nonzero vector in $\ker(\mathbf{A}^T)$
(`contents.tex:191-192`). -/
theorem qrTrailingBlock_mem_ker_transpose {N k : ℕ} {A : Matrix (Fin (N + k)) (Fin N) ℝ}
    {Q : Matrix (Fin (N + k)) (Fin (N + k)) ℝ} {R : Matrix (Fin (N + k)) (Fin N) ℝ}
    (hQR : IsFullQRFactorization A Q R) :
    (qrTrailingBlock Q).IsUnitaryCols ∧
      ∀ z : Fin k → ℝ,
        Aᵀ *ᵥ (qrTrailingBlock Q *ᵥ z) = 0 ∧ (qrTrailingBlock Q *ᵥ z ≠ 0 ↔ z ≠ 0) := by
  have hQtQ := transpose_mul_self_of_mem_unitaryGroup (isFullQRFactorization_iff.mp hQR).1
  have hcols : (qrTrailingBlock Q).IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff]
    ext a b
    have hab : (Qᵀ * Q) (Fin.natAdd N a) (Fin.natAdd N b) =
        (1 : Matrix (Fin (N + k)) (Fin (N + k)) ℝ) (Fin.natAdd N a) (Fin.natAdd N b) := by
      rw [hQtQ]
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Fin.natAdd_inj] using hab
  refine ⟨hcols, fun z ↦ ⟨?_, fun hne hz ↦ hne (by simp [hz]),
    fun hz h0 ↦ hz (hcols.mulVec_injective (by simpa using h0))⟩⟩
  have hexp : qrTrailingBlock Q *ᵥ z = ∑ j : Fin k, z j • qrCokernelVec Q (Fin.natAdd N j) := by
    ext i; simp [Matrix.mulVec, dotProduct, mul_comm]
  rw [hexp, Matrix.mulVec_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [Matrix.mulVec_smul,
    (qrCokernelVec_mem_ker_transpose hQR (q := Fin.natAdd N j) (by simp)).1, smul_zero]

/-- Zero-extension of a vector `n : Fin S → ℝ` along a row-selection map `idx : Fin S → Fin M`,
agreeing with `n` on `idx` (when `idx` is injective) and vanishing outside `Set.range idx`
(`contents.tex:199`). -/
def zeroExtendSubvec {S M : ℕ} (idx : Fin S → Fin M) (n : Fin S → ℝ) : Fin M → ℝ :=
  fun m ↦ ∑ s : Fin S, if idx s = m then n s else 0

/-- Definitional unfolding of `zeroExtendSubvec`. -/
theorem zeroExtendSubvec_def {S M : ℕ} (idx : Fin S → Fin M) (n : Fin S → ℝ) :
    zeroExtendSubvec idx n = fun m ↦ ∑ s : Fin S, if idx s = m then n s else 0 := by
  rfl

@[simp, grind =]
theorem zeroExtendSubvec_apply {S M : ℕ} (idx : Fin S → Fin M) (n : Fin S → ℝ) (m : Fin M) :
    zeroExtendSubvec idx n m = ∑ s : Fin S, if idx s = m then n s else 0 := by
  rfl

/-- At an injective index map `idx`, `zeroExtendSubvec idx n` recovers `n s` at `idx s`. -/
theorem zeroExtendSubvec_apply_idx {S M : ℕ} {idx : Fin S → Fin M} (hidx : Function.Injective idx)
    (n : Fin S → ℝ) (s : Fin S) :
    zeroExtendSubvec idx n (idx s) = n s := by
  rw [zeroExtendSubvec_apply, Finset.sum_eq_single s]
  · simp
  · intro t _ hts; simp [hidx.ne hts]
  · intro hs; exact False.elim (hs (Finset.mem_univ s))

/-- Outside `Set.range idx`, `zeroExtendSubvec idx n` vanishes. -/
theorem zeroExtendSubvec_apply_of_notMem_range {S M : ℕ} {idx : Fin S → Fin M} {m : Fin M}
    (hm : m ∉ Set.range idx) (n : Fin S → ℝ) :
    zeroExtendSubvec idx n m = 0 := by
  rw [zeroExtendSubvec_apply]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  have hne : idx s ≠ m := fun h ↦ hm ⟨s, h⟩
  simp [hne]

/-- Action of $\mathbf{V}^T$ on `zeroExtendSubvec idx n` equals the action of
$(\mathbf{V}_{S*})^T$ on `n`. -/
@[simp]
theorem transpose_mulVec_zeroExtendSubvec {M N S : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (idx : Fin S → Fin M) (n : Fin S → ℝ) :
    Vᵀ *ᵥ zeroExtendSubvec idx n = (V.submatrix idx id)ᵀ *ᵥ n := by
  ext j
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
    zeroExtendSubvec_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_eq_single (idx s)]
  · simp
  · intro m _ hms; simp [Ne.symm hms]
  · intro hm; exact False.elim (hm (Finset.mem_univ (idx s)))

/-- Zero-extending a nonzero cokernel vector of a sketched row submatrix along an injective index
map produces a nonzero cokernel vector of the full matrix $\mathbf{V}$ (`contents.tex:199`). -/
theorem zeroExtendSubvec_mem_ker_transpose_of_injective {M N S : ℕ}
    (V : Matrix (Fin M) (Fin N) ℝ) {idx : Fin S → Fin M} (hidx : Function.Injective idx)
    {n : Fin S → ℝ} (hker : (V.submatrix idx id)ᵀ *ᵥ n = 0) (hne : n ≠ 0) :
    zeroExtendSubvec idx n ≠ 0 ∧ Vᵀ *ᵥ zeroExtendSubvec idx n = 0 := by
  refine ⟨fun h0 ↦ hne ?_, ?_⟩
  · ext s
    have hs := congrFun h0 (idx s)
    rwa [zeroExtendSubvec_apply_idx hidx n s, Pi.zero_apply] at hs
  · rw [transpose_mulVec_zeroExtendSubvec, hker]

/-- Embedding specialization of `zeroExtendSubvec_mem_ker_transpose_of_injective` for
`idx : Fin S ↪ Fin M` (`contents.tex:199`). -/
theorem zeroExtendSubvec_mem_ker_transpose {M N S : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (idx : Fin S ↪ Fin M) {n : Fin S → ℝ}
    (hker : (V.submatrix idx id)ᵀ *ᵥ n = 0) (hne : n ≠ 0) :
    zeroExtendSubvec idx n ≠ 0 ∧ Vᵀ *ᵥ zeroExtendSubvec idx n = 0 := by
  exact zeroExtendSubvec_mem_ker_transpose_of_injective V idx.injective hker hne

end FullQRAndCokernel

/-! ### 2. Planar Givens Rotations and Generic Sweep Combinator -/

section PlanarGivensSteps

/-- Predicate characterizing genuine planar Givens rotation matrices on `Fin S` over $\mathbb{R}$,
i.e., `Matrix.givensMatrix p q c s` with $p \neq q$ and $c^2 + s^2 = 1$. -/
def IsPlanarGivensRotation {S : ℕ} (G : Matrix (Fin S) (Fin S) ℝ) : Prop :=
  ∃ (p q : Fin S) (c s : ℝ), p ≠ q ∧ c ^ 2 + s ^ 2 = 1 ∧ G = Matrix.givensMatrix p q c s

/-- Definitional unfolding of `IsPlanarGivensRotation`. -/
theorem isPlanarGivensRotation_def {S : ℕ} (G : Matrix (Fin S) (Fin S) ℝ) :
    IsPlanarGivensRotation G ↔
      ∃ (p q : Fin S) (c s : ℝ), p ≠ q ∧ c ^ 2 + s ^ 2 = 1 ∧ G = Matrix.givensMatrix p q c s := by
  rfl

@[simp, grind =]
theorem isPlanarGivensRotation_iff {S : ℕ} {G : Matrix (Fin S) (Fin S) ℝ} :
    IsPlanarGivensRotation G ↔
      ∃ (p q : Fin S) (c s : ℝ), p ≠ q ∧ c ^ 2 + s ^ 2 = 1 ∧ G = Matrix.givensMatrix p q c s := by
  rfl

/-- Every planar Givens rotation matrix is orthogonal (`G ∈ Matrix.unitaryGroup (Fin S) ℝ`). -/
theorem IsPlanarGivensRotation.mem_unitaryGroup {S : ℕ} {G : Matrix (Fin S) (Fin S) ℝ}
    (hG : IsPlanarGivensRotation G) : G ∈ Matrix.unitaryGroup (Fin S) ℝ := by
  rcases hG with ⟨p, q, c, s, hpq, hcs, rfl⟩
  exact Matrix.givensMatrix_mem_unitaryGroup hpq (by simpa [Real.norm_eq_abs, sq_abs] using hcs)

private lemma sum_fin_pair {S : ℕ} {p q : Fin S} (hpq : p ≠ q) (f : Fin S → ℝ)
    (hzero : ∀ l : Fin S, l ≠ p → l ≠ q → f l = 0) :
    (∑ l : Fin S, f l) = f p + f q := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
  have hq_mem : q ∈ (Finset.univ : Finset (Fin S)).erase p :=
    Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩
  rw [← Finset.add_sum_erase _ _ hq_mem]
  have hrem : ∑ l ∈ ((Finset.univ : Finset (Fin S)).erase p).erase q, f l = 0 :=
    Finset.sum_eq_zero fun l hl ↦
      hzero l (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1 (Finset.mem_erase.mp hl).1
  rw [hrem, add_zero]

private lemma givensMatrix_mul_apply_piv {S N : ℕ} {p q : Fin S} (hpq : p ≠ q) (c s : ℝ)
    (R : Matrix (Fin S) (Fin N) ℝ) (j : Fin N) :
    (Matrix.givensMatrix p q c s * R) p j = c * R p j + s * R q j := by
  rw [Matrix.mul_apply, sum_fin_pair hpq]
  · rw [Matrix.givensMatrix_apply_pp, Matrix.givensMatrix_apply_pq hpq]
  · intro l hlp hlq
    rw [Matrix.givensMatrix_apply_of_ne_col hlp hlq]
    simp [hlp.symm]

private lemma givensMatrix_mul_apply_target {S N : ℕ} {p q : Fin S} (hpq : p ≠ q) (c s : ℝ)
    (R : Matrix (Fin S) (Fin N) ℝ) (j : Fin N) :
    (Matrix.givensMatrix p q c s * R) q j = -s * R p j + c * R q j := by
  rw [Matrix.mul_apply, sum_fin_pair hpq]
  · rw [Matrix.givensMatrix_apply_qp hpq, Matrix.givensMatrix_apply_qq hpq, star_trivial,
      star_trivial]
  · intro l hlp hlq
    rw [Matrix.givensMatrix_apply_of_ne_col hlp hlq]
    simp [hlq.symm]

private lemma givensMatrix_mul_apply_other {S N : ℕ} {p q i : Fin S} (hip : i ≠ p) (hiq : i ≠ q)
    (c s : ℝ) (R : Matrix (Fin S) (Fin N) ℝ) (j : Fin N) :
    (Matrix.givensMatrix p q c s * R) i j = R i j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [Matrix.givensMatrix_apply_of_ne_row hip hiq]; simp
  · intro l _ hli; rw [Matrix.givensMatrix_apply_of_ne_row hip hiq]; simp [hli.symm]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

private lemma mul_transpose_givensMatrix_apply_target {S : ℕ} {p q : Fin S} (hpq : p ≠ q)
    (c s : ℝ) (Q : Matrix (Fin S) (Fin S) ℝ) (i : Fin S) :
    (Q * (Matrix.givensMatrix p q c s)ᵀ) i q = -s * Q i p + c * Q i q := by
  rw [← Matrix.transpose_apply (Q * (Matrix.givensMatrix p q c s)ᵀ) q i, Matrix.transpose_mul,
    Matrix.transpose_transpose, givensMatrix_mul_apply_target hpq]
  simp

private lemma mul_transpose_givensMatrix_apply_other {S : ℕ} {p q j : Fin S}
    (hjp : j ≠ p) (hjq : j ≠ q) (c s : ℝ) (Q : Matrix (Fin S) (Fin S) ℝ) (i : Fin S) :
    (Q * (Matrix.givensMatrix p q c s)ᵀ) i j = Q i j := by
  rw [← Matrix.transpose_apply (Q * (Matrix.givensMatrix p q c s)ᵀ) j i, Matrix.transpose_mul,
    Matrix.transpose_transpose, givensMatrix_mul_apply_other hjp hjq]
  simp

/-- Each planar Givens rotation modifies at most two columns of $\mathbf{Q}$ (under
$\mathbf{Q} \mapsto \mathbf{Q}\mathbf{G}^T$) and at most two rows of $\mathbf{R}$ (under
$\mathbf{R} \mapsto \mathbf{G}\mathbf{R}$), requiring $\mathcal{O}(S + N)$ scalar operations. -/
theorem IsPlanarGivensRotation.two_row_col_locality {S N : ℕ} {G : Matrix (Fin S) (Fin S) ℝ}
    (hG : IsPlanarGivensRotation G) (Q : Matrix (Fin S) (Fin S) ℝ)
    (R : Matrix (Fin S) (Fin N) ℝ) :
    ∃ p q : Fin S, p ≠ q ∧
      (∀ i j : Fin S, j ≠ p → j ≠ q → (Q * Gᵀ) i j = Q i j) ∧
      (∀ (i : Fin S) (j : Fin N), i ≠ p → i ≠ q → (G * R) i j = R i j) := by
  rcases hG with ⟨p, q, c, s, hpq, _, rfl⟩
  exact ⟨p, q, hpq, fun i j hjp hjq ↦ mul_transpose_givensMatrix_apply_other hjp hjq c s Q i,
    fun i j hip hiq ↦ givensMatrix_mul_apply_other hip hiq c s R j⟩

/-- Single Givens QR transformation $(\mathbf{Q}, \mathbf{R}) \mapsto
(\mathbf{Q}\mathbf{G}^T, \mathbf{G}\mathbf{R})$. -/
def applyGivensQR {S N : ℕ} (G : Matrix (Fin S) (Fin S) ℝ)
    (st : Matrix (Fin S) (Fin S) ℝ × Matrix (Fin S) (Fin N) ℝ) :
    Matrix (Fin S) (Fin S) ℝ × Matrix (Fin S) (Fin N) ℝ :=
  (st.1 * Gᵀ, G * st.2)

/-- Definitional unfolding of `applyGivensQR`. -/
theorem applyGivensQR_def {S N : ℕ} (G : Matrix (Fin S) (Fin S) ℝ)
    (st : Matrix (Fin S) (Fin S) ℝ × Matrix (Fin S) (Fin N) ℝ) :
    applyGivensQR G st = (st.1 * Gᵀ, G * st.2) := by
  rfl

private lemma applyGivensQR_preserves_orthog_and_mul {S N : ℕ} {G : Matrix (Fin S) (Fin S) ℝ}
    (hG : IsPlanarGivensRotation G)
    {st : Matrix (Fin S) (Fin S) ℝ × Matrix (Fin S) (Fin N) ℝ}
    (hQ : st.1 ∈ Matrix.unitaryGroup (Fin S) ℝ) :
    (applyGivensQR G st).1 ∈ Matrix.unitaryGroup (Fin S) ℝ ∧
      (applyGivensQR G st).1 * (applyGivensQR G st).2 = st.1 * st.2 := by
  have hGu := hG.mem_unitaryGroup
  refine ⟨Submonoid.mul_mem _ hQ (transpose_mem_unitaryGroup hGu), ?_⟩
  rw [applyGivensQR_def]
  dsimp only
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Gᵀ, transpose_mul_self_of_mem_unitaryGroup hGu,
    Matrix.one_mul]

private lemma foldl_applyGivensQR {S N : ℕ} (Gs : List (Matrix (Fin S) (Fin S) ℝ))
    (st : Matrix (Fin S) (Fin S) ℝ × Matrix (Fin S) (Fin N) ℝ) :
    Gs.foldl (fun s G ↦ applyGivensQR G s) st =
      (st.1 * (Gs.map Matrix.transpose).prod, Gs.reverse.prod * st.2) := by
  rcases st with ⟨Q, R⟩
  induction Gs generalizing Q R with
  | nil => simp
  | cons G tl ih =>
    rw [List.foldl_cons, applyGivensQR_def, ih]
    simp [Matrix.mul_assoc]

/-- Planar Givens rotation matrix chosen to annihilate entry `(r₀, target)` of
$\mathbf{Q}\mathbf{G}^T$ against pivot column `(r₀, piv)`. -/
noncomputable def givensColAnnihilateMatrix {S : ℕ} (Q : Matrix (Fin S) (Fin S) ℝ)
    (r₀ piv target : Fin S) : Matrix (Fin S) (Fin S) ℝ :=
  Matrix.givensMatrix piv target
    (Matrix.givensCos (Q r₀ piv) (Q r₀ target))
    (Matrix.givensSin (Q r₀ piv) (Q r₀ target))

/-- Planar Givens rotation matrix chosen to annihilate entry `(target, col)` of
$\mathbf{G}\mathbf{R}$ against pivot row `(piv, col)`. -/
noncomputable def givensRowAnnihilateMatrix {S N : ℕ} (R : Matrix (Fin S) (Fin N) ℝ)
    (piv target : Fin S) (col : Fin N) : Matrix (Fin S) (Fin S) ℝ :=
  Matrix.givensMatrix piv target
    (Matrix.givensCos (R piv col) (R target col))
    (Matrix.givensSin (R piv col) (R target col))

private lemma applyGivensCol_step {S N : ℕ} (r₀ : Fin S) {piv tgt : Fin S} (hpne : piv ≠ tgt)
    (st : Matrix (Fin S) (Fin S) ℝ × Matrix (Fin S) (Fin N) ℝ) :
    let st' := applyGivensQR (givensColAnnihilateMatrix st.1 r₀ piv tgt) st
    IsPlanarGivensRotation (givensColAnnihilateMatrix st.1 r₀ piv tgt) ∧
      st'.1 r₀ tgt = 0 ∧
      (∀ col : Fin S, col ≠ piv → col ≠ tgt → st'.1 r₀ col = st.1 r₀ col) ∧
      (∀ col : Fin N, st.2 piv col = 0 → st.2 tgt col = 0 →
        st'.2 piv col = 0 ∧ st'.2 tgt col = 0) ∧
      (∀ (r : Fin S) (col : Fin N), r ≠ piv → r ≠ tgt → st'.2 r col = st.2 r col) := by
  refine ⟨⟨piv, tgt, _, _, hpne, ?_, rfl⟩, ?_,
    fun col hcp hct ↦ mul_transpose_givensMatrix_apply_other hcp hct _ _ st.1 r₀,
    fun col hp0 ht0 ↦ ?_,
    fun r col hrp hrt ↦ givensMatrix_mul_apply_other hrp hrt _ _ st.2 col⟩
  · simpa [Real.norm_eq_abs, sq_abs] using
      Matrix.norm_sq_givensCos_add_norm_sq_givensSin (st.1 r₀ piv) (st.1 r₀ tgt)
  · dsimp only [applyGivensQR, givensColAnnihilateMatrix]
    rw [mul_transpose_givensMatrix_apply_target hpne]
    simpa using Matrix.neg_star_givensSin_mul_add_star_givensCos_mul (st.1 r₀ piv) (st.1 r₀ tgt)
  · dsimp only [applyGivensQR, givensColAnnihilateMatrix]
    rw [givensMatrix_mul_apply_piv hpne, givensMatrix_mul_apply_target hpne, hp0, ht0]
    simp

private lemma applyGivensRow_step {S N : ℕ} {piv tgt : Fin S} (hpne : piv ≠ tgt) (col₀ : Fin N)
    (st : Matrix (Fin S) (Fin S) ℝ × Matrix (Fin S) (Fin N) ℝ) :
    let st' := applyGivensQR (givensRowAnnihilateMatrix st.2 piv tgt col₀) st
    IsPlanarGivensRotation (givensRowAnnihilateMatrix st.2 piv tgt col₀) ∧
      st'.2 tgt col₀ = 0 ∧
      (∀ col : Fin N, st.2 piv col = 0 → st.2 tgt col = 0 →
        st'.2 piv col = 0 ∧ st'.2 tgt col = 0) ∧
      (∀ (r : Fin S) (col : Fin N), r ≠ piv → r ≠ tgt → st'.2 r col = st.2 r col) := by
  refine ⟨⟨piv, tgt, _, _, hpne, ?_, rfl⟩, ?_, fun col hp0 ht0 ↦ ?_,
    fun r col hrp hrt ↦ givensMatrix_mul_apply_other hrp hrt _ _ st.2 col⟩
  · simpa [Real.norm_eq_abs, sq_abs] using
      Matrix.norm_sq_givensCos_add_norm_sq_givensSin (st.2 piv col₀) (st.2 tgt col₀)
  · dsimp only [applyGivensQR, givensRowAnnihilateMatrix]
    rw [givensMatrix_mul_apply_target hpne]
    simpa using Matrix.neg_star_givensSin_mul_add_star_givensCos_mul (st.2 piv col₀) (st.2 tgt col₀)
  · dsimp only [applyGivensQR, givensRowAnnihilateMatrix]
    rw [givensMatrix_mul_apply_piv hpne, givensMatrix_mul_apply_target hpne, hp0, ht0]
    simp

private def runSteps {S N : ℕ} :
    (m : ℕ) →
    (∀ k, k < m → Matrix (Fin S) (Fin S) ℝ × Matrix (Fin S) (Fin N) ℝ →
      Matrix (Fin S) (Fin S) ℝ) →
    Matrix (Fin S) (Fin S) ℝ × Matrix (Fin S) (Fin N) ℝ →
    (Matrix (Fin S) (Fin S) ℝ × Matrix (Fin S) (Fin N) ℝ) ×
      List (Matrix (Fin S) (Fin S) ℝ)
  | 0, _, st => (st, [])
  | k + 1, mkG, st =>
    let res := runSteps k (fun i hi ↦ mkG i (Nat.lt_succ_of_lt hi)) st
    let G := mkG k (Nat.lt_succ_self k) res.1
    (applyGivensQR G res.1, res.2 ++ [G])

private lemma runSteps_spec {S N : ℕ} (m : ℕ)
    (mkG : ∀ k, k < m → Matrix (Fin S) (Fin S) ℝ × Matrix (Fin S) (Fin N) ℝ →
      Matrix (Fin S) (Fin S) ℝ)
    (hpl : ∀ k (hk : k < m) st, IsPlanarGivensRotation (mkG k hk st))
    (st₀ : Matrix (Fin S) (Fin S) ℝ × Matrix (Fin S) (Fin N) ℝ) :
    let res := runSteps m mkG st₀
    res.2.length = m ∧ (∀ G ∈ res.2, IsPlanarGivensRotation G) ∧
      res.2.foldl (fun s G ↦ applyGivensQR G s) st₀ = res.1 ∧
      (st₀.1 ∈ Matrix.unitaryGroup (Fin S) ℝ →
        res.1.1 ∈ Matrix.unitaryGroup (Fin S) ℝ ∧ res.1.1 * res.1.2 = st₀.1 * st₀.2) := by
  induction m with
  | zero => simp [runSteps]
  | succ k ih =>
    rcases ih (fun i hi ↦ mkG i (Nat.lt_succ_of_lt hi))
      (fun i hi s ↦ hpl i (Nat.lt_succ_of_lt hi) s) with ⟨hlen, hGpl, hfold, horth⟩
    let res := runSteps k (fun i hi ↦ mkG i (Nat.lt_succ_of_lt hi)) st₀
    have hkpl := hpl k (Nat.lt_succ_self k) res.1
    refine ⟨by simp [runSteps, hlen], ?_, by simp [runSteps, List.foldl_append, hfold], ?_⟩
    · intro G hG
      simp only [runSteps, List.mem_append, List.mem_singleton] at hG
      exact hG.elim (hGpl G) (fun h ↦ h ▸ hkpl)
    · intro hQ₀
      rcases horth hQ₀ with ⟨hQk, hmulk⟩
      rcases applyGivensQR_preserves_orthog_and_mul hkpl hQk with ⟨hQ', hmul'⟩
      exact ⟨hQ', hmul'.trans hmulk⟩

private lemma runSteps_invariant {S N : ℕ} (m : ℕ)
    (mkG : ∀ k, k < m → Matrix (Fin S) (Fin S) ℝ × Matrix (Fin S) (Fin N) ℝ →
      Matrix (Fin S) (Fin S) ℝ)
    (st₀ : Matrix (Fin S) (Fin S) ℝ × Matrix (Fin S) (Fin N) ℝ)
    (P : ℕ → Matrix (Fin S) (Fin S) ℝ × Matrix (Fin S) (Fin N) ℝ → Prop)
    (h0 : P 0 st₀)
    (hstep : ∀ k (hk : k < m) st, P k st → P (k + 1) (applyGivensQR (mkG k hk st) st)) :
    P m (runSteps m mkG st₀).1 := by
  induction m with
  | zero => exact h0
  | succ k ih =>
    exact hstep k (Nat.lt_succ_self k) _
      (ih (fun i hi ↦ mkG i (Nat.lt_succ_of_lt hi))
        (fun i hi s hs ↦ hstep i (Nat.lt_succ_of_lt hi) s hs))

end PlanarGivensSteps

/-! ### 3. Givens Row Downdate (`\eqref{eq:qr-downdate}`, `supp_content.tex:32-41`) -/

section GivensRowDowndate

private noncomputable def downdateRightRun {S N : ℕ} (jRem : Fin S)
    (st : Matrix (Fin S) (Fin S) ℝ × Matrix (Fin S) (Fin N) ℝ) :=
  runSteps (S - 1 - (jRem : ℕ))
    (fun k hk s ↦ givensColAnnihilateMatrix s.1 jRem
      ⟨S - 2 - k, by have := jRem.isLt; omega⟩ ⟨S - 1 - k, by have := jRem.isLt; omega⟩) st

private noncomputable def downdateLeftRun {S N : ℕ} (jRem : Fin S)
    (st : Matrix (Fin S) (Fin S) ℝ × Matrix (Fin S) (Fin N) ℝ) :=
  runSteps (jRem : ℕ)
    (fun k hk s ↦ givensColAnnihilateMatrix s.1 jRem jRem
      ⟨(jRem : ℕ) - 1 - k, by have := jRem.isLt; omega⟩) st

/-- Two-sweep Givens row downdate (`\eqref{eq:qr-downdate}`, `supp_content.tex:32-41`): transforms
row `jRem` of $\mathbf{Q}$ to $\pm \mathbf{e}_{j_{\mathrm{rem}}}^T$ via $S - 1$ planar Givens
rotations while preserving orthogonality, $\mathbf{Q}\mathbf{R} = \mathbf{A}$, and the
upper-trapezoidal structure of $\mathbf{R}$ upon deleting row `jRem`. -/
noncomputable def givensRowDowndate {S N : ℕ} (Q : Matrix (Fin S) (Fin S) ℝ)
    (R : Matrix (Fin S) (Fin N) ℝ) (jRem : Fin S) :
    Matrix (Fin S) (Fin S) ℝ × Matrix (Fin S) (Fin N) ℝ :=
  (downdateLeftRun jRem (downdateRightRun jRem (Q, R)).1).1

/-- Exact sequence of $S - 1$ planar Givens rotation matrices executed by `givensRowDowndate`. -/
noncomputable def givensDowndateRotations {S N : ℕ} (Q : Matrix (Fin S) (Fin S) ℝ)
    (R : Matrix (Fin S) (Fin N) ℝ) (jRem : Fin S) : List (Matrix (Fin S) (Fin S) ℝ) :=
  let r1 := downdateRightRun jRem (Q, R)
  r1.2 ++ (downdateLeftRun jRem r1.1).2

private lemma downdateRightRun_spec {S N : ℕ} (jRem : Fin S)
    (st : Matrix (Fin S) (Fin S) ℝ × Matrix (Fin S) (Fin N) ℝ) :
    let res := downdateRightRun jRem st
    res.2.length = S - 1 - (jRem : ℕ) ∧ (∀ G ∈ res.2, IsPlanarGivensRotation G) ∧
      res.2.foldl (fun s G ↦ applyGivensQR G s) st = res.1 ∧
      (st.1 ∈ Matrix.unitaryGroup (Fin S) ℝ →
        res.1.1 ∈ Matrix.unitaryGroup (Fin S) ℝ ∧ res.1.1 * res.1.2 = st.1 * st.2) := by
  refine runSteps_spec _ _ (fun k hk s ↦ (applyGivensCol_step jRem ?_ s).1) st
  intro h; have hv := congrArg Fin.val h; dsimp at hv; have := jRem.isLt; omega

private lemma downdateLeftRun_spec {S N : ℕ} (jRem : Fin S)
    (st : Matrix (Fin S) (Fin S) ℝ × Matrix (Fin S) (Fin N) ℝ) :
    let res := downdateLeftRun jRem st
    res.2.length = (jRem : ℕ) ∧ (∀ G ∈ res.2, IsPlanarGivensRotation G) ∧
      res.2.foldl (fun s G ↦ applyGivensQR G s) st = res.1 ∧
      (st.1 ∈ Matrix.unitaryGroup (Fin S) ℝ →
        res.1.1 ∈ Matrix.unitaryGroup (Fin S) ℝ ∧ res.1.1 * res.1.2 = st.1 * st.2) := by
  refine runSteps_spec _ _ (fun k hk s ↦ (applyGivensCol_step jRem ?_ s).1) st
  intro h; have hv := congrArg Fin.val h; dsimp at hv; omega

/-- Matrix-product factorization and exact count ($S - 1$) of planar Givens rotations in
`givensRowDowndate` (`\eqref{eq:qr-downdate}`). -/
theorem givensDowndateRotations_spec {S N : ℕ} (Q : Matrix (Fin S) (Fin S) ℝ)
    (R : Matrix (Fin S) (Fin N) ℝ) (jRem : Fin S) :
    (givensDowndateRotations Q R jRem).length = S - 1 ∧
      (∀ G ∈ givensDowndateRotations Q R jRem, IsPlanarGivensRotation G) ∧
      givensRowDowndate Q R jRem =
        (Q * ((givensDowndateRotations Q R jRem).map Matrix.transpose).prod,
          (givensDowndateRotations Q R jRem).reverse.prod * R) := by
  have hj := jRem.isLt
  rcases downdateRightRun_spec jRem (Q, R) with ⟨hl1, hp1, hf1, _⟩
  rcases downdateLeftRun_spec jRem (downdateRightRun jRem (Q, R)).1 with ⟨hl2, hp2, hf2, _⟩
  refine ⟨by simp only [givensDowndateRotations, List.length_append, hl1, hl2]; omega,
    fun G hG ↦ (List.mem_append.mp hG).elim (hp1 G) (hp2 G), ?_⟩
  rw [← foldl_applyGivensQR _ (Q, R)]
  simp only [givensDowndateRotations, List.foldl_append, hf1, hf2, givensRowDowndate]

private lemma downdate_core_props {S N : ℕ} {A : Matrix (Fin S) (Fin N) ℝ}
    {Q : Matrix (Fin S) (Fin S) ℝ} {R : Matrix (Fin S) (Fin N) ℝ}
    (hQR : IsFullQRFactorization A Q R) (jRem : Fin S) :
    let Q_down := (givensRowDowndate Q R jRem).1
    let R_down := (givensRowDowndate Q R jRem).2
    Q_down ∈ Matrix.unitaryGroup (Fin S) ℝ ∧ Q_down * R_down = A ∧
      (∀ j : Fin S, j ≠ jRem → Q_down jRem j = 0 ∧ Q_down j jRem = 0) ∧
      (Q_down jRem jRem = 1 ∨ Q_down jRem jRem = -1) ∧
      Q_down jRem jRem • R_down jRem = A jRem ∧
      (∀ (r : Fin S) (col : Fin N), (r : ℕ) < (jRem : ℕ) → (col : ℕ) < (r : ℕ) →
        R_down r col = 0) ∧
      (∀ (r : Fin S) (col : Fin N), (jRem : ℕ) < (r : ℕ) → (col : ℕ) + 1 < (r : ℕ) →
        R_down r col = 0) := by
  rcases isFullQRFactorization_iff.mp hQR with ⟨hQ0, hR0, hA0⟩
  have hj := jRem.isLt
  have hInvR :
      let s1 := (downdateRightRun jRem (Q, R)).1
      (∀ col : Fin S, (jRem : ℕ) < (col : ℕ) → s1.1 jRem col = 0) ∧
        (∀ (r : Fin S) (col : Fin N), (r : ℕ) ≤ (jRem : ℕ) → (col : ℕ) < (r : ℕ) →
          s1.2 r col = 0) ∧
        (∀ (r : Fin S) (col : Fin N), (jRem : ℕ) < (r : ℕ) → (col : ℕ) + 1 < (r : ℕ) →
          s1.2 r col = 0) := by
    have hraw := runSteps_invariant (S - 1 - (jRem : ℕ))
      (fun k hk s ↦ givensColAnnihilateMatrix s.1 jRem
        ⟨S - 2 - k, by omega⟩ ⟨S - 1 - k, by omega⟩) (Q, R)
      (fun k st ↦
        (∀ col : Fin S, S - 1 - k < (col : ℕ) → st.1 jRem col = 0) ∧
        (∀ (r : Fin S) (col : Fin N), (r : ℕ) ≤ S - 1 - k → (col : ℕ) < (r : ℕ) →
          st.2 r col = 0) ∧
        (∀ (r : Fin S) (col : Fin N), S - 1 - k < (r : ℕ) → (col : ℕ) + 1 < (r : ℕ) →
          st.2 r col = 0))
      ⟨fun col hc ↦ by have := col.isLt; omega,
        fun r col _ hcr ↦ Matrix.isUpperTrapezoidal_iff.mp hR0 r col hcr,
        fun r _ hr ↦ by have := r.isLt; omega⟩
      (fun k hk st ⟨hQz, hRt, hRb⟩ ↦ by
        let piv : Fin S := ⟨S - 2 - k, by omega⟩
        let tgt : Fin S := ⟨S - 1 - k, by omega⟩
        have hpne : piv ≠ tgt := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp [piv, tgt] at hv; omega
        rcases applyGivensCol_step jRem hpne st with ⟨_, hQtgt, hQoth, hR00, hRoth⟩
        refine ⟨fun col hcol ↦ ?_, fun r col hr hcr ↦ ?_, fun r col hr hcr ↦ ?_⟩
        · by_cases hct : col = tgt
          · subst hct; exact hQtgt
          · have hcp : col ≠ piv := fun h ↦ by subst h; dsimp [piv] at hcol; omega
            have hne_v : (col : ℕ) ≠ S - 1 - k := fun h ↦ hct (Fin.ext h)
            exact (hQoth col hcp hct).trans (hQz col (by omega))
        · by_cases hrp : r = piv
          · subst hrp
            exact (hR00 col (hRt piv col (by dsimp [piv]; omega) hcr)
              (hRt tgt col (by dsimp [tgt]; omega) (by dsimp [piv, tgt] at hcr ⊢; omega))).1
          · have hrt : r ≠ tgt := fun h ↦ by subst h; dsimp [tgt] at hr; omega
            exact (hRoth r col hrp hrt).trans (hRt r col (by omega) hcr)
        · by_cases hrt : r = tgt
          · subst hrt
            exact (hR00 col (hRt piv col (by dsimp [piv]; omega)
                (by dsimp [piv, tgt] at hcr ⊢; omega))
              (hRt tgt col (by dsimp [tgt]; omega) (by dsimp [tgt] at hcr ⊢; omega))).2
          · have hrp : r ≠ piv := fun h ↦ by subst h; dsimp [piv] at hr; omega
            have hne_v : (r : ℕ) ≠ S - 1 - k := fun h ↦ hrt (Fin.ext h)
            exact (hRoth r col hrp hrt).trans (hRb r col (by omega) hcr))
    have hsub : S - 1 - (S - 1 - (jRem : ℕ)) = (jRem : ℕ) := by omega
    simpa [downdateRightRun, hsub] using hraw
  rcases hInvR with ⟨hQz1, hRt1, hRb1⟩
  have hInvL :
      (∀ col : Fin S, col ≠ jRem → (givensRowDowndate Q R jRem).1 jRem col = 0) ∧
        (∀ (r : Fin S) (col : Fin N), (r : ℕ) < (jRem : ℕ) → (col : ℕ) < (r : ℕ) →
          (givensRowDowndate Q R jRem).2 r col = 0) ∧
        (∀ (r : Fin S) (col : Fin N), (jRem : ℕ) < (r : ℕ) → (col : ℕ) + 1 < (r : ℕ) →
          (givensRowDowndate Q R jRem).2 r col = 0) := by
    have hraw := runSteps_invariant (jRem : ℕ)
      (fun k hk s ↦ givensColAnnihilateMatrix s.1 jRem jRem
        ⟨(jRem : ℕ) - 1 - k, by omega⟩) (downdateRightRun jRem (Q, R)).1
      (fun k st ↦
        (∀ col : Fin S, col ≠ jRem → (jRem : ℕ) - k ≤ (col : ℕ) → st.1 jRem col = 0) ∧
        (∀ (r : Fin S) (col : Fin N), (r : ℕ) < (jRem : ℕ) → (col : ℕ) < (r : ℕ) →
          st.2 r col = 0) ∧
        (∀ col : Fin N, (col : ℕ) < (jRem : ℕ) - k → st.2 jRem col = 0) ∧
        (∀ (r : Fin S) (col : Fin N), (jRem : ℕ) < (r : ℕ) → (col : ℕ) + 1 < (r : ℕ) →
          st.2 r col = 0))
      ⟨fun col hne hge ↦ hQz1 col (lt_of_le_of_ne (by omega) (Fin.val_ne_of_ne hne.symm)),
        fun r col hr hcr ↦ hRt1 r col hr.le hcr,
        fun col hc ↦ hRt1 jRem col le_rfl (by omega), hRb1⟩
      (fun k hk st ⟨hQz, hRlt, hRj, hRgt⟩ ↦ by
        let tgt : Fin S := ⟨(jRem : ℕ) - 1 - k, by omega⟩
        have hpne : jRem ≠ tgt := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp [tgt] at hv; omega
        rcases applyGivensCol_step jRem hpne st with ⟨_, hQtgt, hQoth, hR00, hRoth⟩
        refine ⟨fun col hne hge ↦ ?_, fun r col hr hcr ↦ ?_, fun col hc ↦ ?_,
          fun r col hr hcr ↦ ?_⟩
        · by_cases hct : col = tgt
          · subst hct; exact hQtgt
          · have hne_v : (col : ℕ) ≠ (jRem : ℕ) - 1 - k := fun h ↦ hct (Fin.ext h)
            exact (hQoth col hne hct).trans (hQz col hne (by omega))
        · have hrj : r ≠ jRem := Fin.ne_of_lt hr
          by_cases hrt : r = tgt
          · subst hrt
            exact (hR00 col (hRj col (by dsimp [tgt] at hcr; omega)) (hRlt tgt col hr hcr)).2
          · exact (hRoth r col hrj hrt).trans (hRlt r col hr hcr)
        · exact (hR00 col (hRj col (by omega))
            (hRlt tgt col (by dsimp [tgt]; omega) (by dsimp [tgt]; omega))).1
        · have hrj : r ≠ jRem := (Fin.ne_of_lt hr).symm
          have hrt : r ≠ tgt := fun h ↦ by subst h; dsimp [tgt] at hr; omega
          exact (hRoth r col hrj hrt).trans (hRgt r col hr hcr))
    rcases hraw with ⟨hrow0, hRlt, _, hRgt⟩
    exact ⟨fun col hne ↦ hrow0 col hne (by simp), hRlt, hRgt⟩
  rcases hInvL with ⟨hrow, hRlt, hRgt⟩
  rcases (downdateRightRun_spec jRem (Q, R)).2.2.2 hQ0 with ⟨hQ1, hmul1⟩
  rcases (downdateLeftRun_spec jRem (downdateRightRun jRem (Q, R)).1).2.2.2 hQ1 with ⟨hQd, hmul2⟩
  have hQd' : (givensRowDowndate Q R jRem).1 ∈ Matrix.unitaryGroup (Fin S) ℝ := hQd
  have hmuld : (givensRowDowndate Q R jRem).1 * (givensRowDowndate Q R jRem).2 = A :=
    hmul2.trans (hmul1.trans hA0.symm)
  have hQQt := mul_transpose_self_of_mem_unitaryGroup hQd'
  have hdiag_sq : (givensRowDowndate Q R jRem).1 jRem jRem ^ 2 = 1 := by
    have h1 : ((givensRowDowndate Q R jRem).1 * (givensRowDowndate Q R jRem).1ᵀ) jRem jRem =
        (1 : Matrix (Fin S) (Fin S) ℝ) jRem jRem := by rw [hQQt]
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single jRem] at h1
    · simpa [sq] using h1
    · intro j _ hjne; rw [hrow j hjne, zero_mul]
    · intro hm; exact False.elim (hm (Finset.mem_univ jRem))
  have hpm := sq_eq_one_iff.mp hdiag_sq
  have hdiag_ne : (givensRowDowndate Q R jRem).1 jRem jRem ≠ 0 := by
    rcases hpm with h | h <;> simp [h]
  have hcol : ∀ i : Fin S, i ≠ jRem → (givensRowDowndate Q R jRem).1 i jRem = 0 := fun i hine ↦ by
    have h0 : ((givensRowDowndate Q R jRem).1 * (givensRowDowndate Q R jRem).1ᵀ) i jRem =
        (1 : Matrix (Fin S) (Fin S) ℝ) i jRem := by rw [hQQt]
    rw [Matrix.mul_apply, Matrix.one_apply_ne hine, Finset.sum_eq_single jRem] at h0
    · rw [Matrix.transpose_apply] at h0
      exact (mul_eq_zero.mp h0).resolve_right hdiag_ne
    · intro j _ hjne; rw [Matrix.transpose_apply, hrow j hjne, mul_zero]
    · intro hm; exact False.elim (hm (Finset.mem_univ jRem))
  have hArow : (givensRowDowndate Q R jRem).1 jRem jRem • (givensRowDowndate Q R jRem).2 jRem =
      A jRem := by
    ext col
    have hm : ((givensRowDowndate Q R jRem).1 * (givensRowDowndate Q R jRem).2) jRem col =
        A jRem col := by rw [hmuld]
    rw [Matrix.mul_apply, Finset.sum_eq_single jRem] at hm
    · simpa [Pi.smul_apply, smul_eq_mul] using hm
    · intro j _ hjne; rw [hrow j hjne, zero_mul]
    · intro hm'; exact False.elim (hm' (Finset.mem_univ jRem))
  exact ⟨hQd', hmuld, fun j hjne ↦ ⟨hrow j hjne, hcol j hjne⟩, hpm, hArow, hRlt, hRgt⟩

/-- Specification of `givensRowDowndate` (`\eqref{eq:qr-downdate}`, `contents.tex:228-262`):
given a full QR factorization $\mathbf{A} = \mathbf{Q}\mathbf{R}$ on `Fin (S + 1) × Fin N` and a
target row `jRem`, `givensRowDowndate` preserves orthogonality and $\mathbf{Q}\mathbf{R} =
\mathbf{A}$, sets row and column `jRem` of $\mathbf{Q}_{\mathrm{down}}$ to
$\pm \mathbf{e}_{j_{\mathrm{rem}}}$, recovers row `jRem` of $\mathbf{A}$, and restricts via
`jRem.succAbove` to a full QR factorization of the row-deleted matrix. -/
theorem givensRowDowndate_spec {S N : ℕ} {A : Matrix (Fin (S + 1)) (Fin N) ℝ}
    {Q : Matrix (Fin (S + 1)) (Fin (S + 1)) ℝ} {R : Matrix (Fin (S + 1)) (Fin N) ℝ}
    (hQR : IsFullQRFactorization A Q R) (jRem : Fin (S + 1)) :
    let Q_down := (givensRowDowndate Q R jRem).1
    let R_down := (givensRowDowndate Q R jRem).2
    (Q_down ∈ Matrix.unitaryGroup (Fin (S + 1)) ℝ ∧ Q_down * R_down = A) ∧
      ((∀ j : Fin (S + 1), j ≠ jRem → Q_down jRem j = 0 ∧ Q_down j jRem = 0) ∧
        (Q_down jRem jRem = 1 ∨ Q_down jRem jRem = -1)) ∧
      Q_down jRem jRem • R_down jRem = A jRem ∧
      IsFullQRFactorization (A.submatrix jRem.succAbove id)
        (Q_down.submatrix jRem.succAbove jRem.succAbove)
        (R_down.submatrix jRem.succAbove id) := by
  rcases downdate_core_props hQR jRem with ⟨hQd, hmuld, hrc, hpm, hArow, hRlt, hRgt⟩
  refine ⟨⟨hQd, hmuld⟩, ⟨hrc, hpm⟩, hArow, isFullQRFactorization_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · rw [Matrix.mem_unitaryGroup_iff', star_real_matrix_eq_transpose]
    have hQtQ := transpose_mul_self_of_mem_unitaryGroup hQd
    ext a b
    have hab : ((givensRowDowndate Q R jRem).1ᵀ * (givensRowDowndate Q R jRem).1)
        (jRem.succAbove a) (jRem.succAbove b) =
        (1 : Matrix (Fin (S + 1)) (Fin (S + 1)) ℝ) (jRem.succAbove a) (jRem.succAbove b) := by
      rw [hQtQ]
    rw [Matrix.mul_apply, Fin.sum_univ_succAbove _ jRem] at hab
    rw [Matrix.transpose_apply, (hrc (jRem.succAbove b) (Fin.succAbove_ne jRem b)).1,
      mul_zero, zero_add] at hab
    simpa [Matrix.mul_apply, Matrix.one_apply,
      (Fin.succAbove_right_injective (p := jRem)).eq_iff] using hab
  · rw [Matrix.isUpperTrapezoidal_iff]
    intro r' col hcr
    simp only [Matrix.submatrix_apply, id_eq]
    by_cases hlt : r'.castSucc < jRem
    · rw [Fin.succAbove_of_castSucc_lt jRem r' hlt]
      exact hRlt r'.castSucc col hlt (by simpa using hcr)
    · rw [Fin.succAbove_of_le_castSucc jRem r' (le_of_not_gt hlt)]
      have hle : (jRem : ℕ) ≤ (r' : ℕ) := by
        have hle' : (jRem : ℕ) ≤ (r'.castSucc : ℕ) := Fin.le_iff_val_le_val.mp (le_of_not_gt hlt)
        simpa using hle'
      exact hRgt r'.succ col (by simp; omega) (by simp; omega)
  · ext r' col
    have hm : ((givensRowDowndate Q R jRem).1 * (givensRowDowndate Q R jRem).2)
        (jRem.succAbove r') col = A (jRem.succAbove r') col := by rw [hmuld]
    rw [Matrix.submatrix_apply, id_eq, ← hm, Matrix.mul_apply, Fin.sum_univ_succAbove _ jRem]
    rw [(hrc (jRem.succAbove r') (Fin.succAbove_ne jRem r')).2, zero_mul, zero_add]
    simp [Matrix.mul_apply]

end GivensRowDowndate

/-! ### 4. Givens Row Update (`\eqref{eq:qr-update}`) and Algorithm S1 -/

section GivensRowUpdateAndAlgS1

private def resetDowndatePair {S N : ℕ}
    (st : Matrix (Fin S) (Fin S) ℝ × Matrix (Fin S) (Fin N) ℝ)
    (jRem : Fin S) (vNew : Fin N → ℝ) :
    Matrix (Fin S) (Fin S) ℝ × Matrix (Fin S) (Fin N) ℝ :=
  (st.1.updateRow jRem (fun c ↦ if c = jRem then 1 else st.1 jRem c),
    st.2.updateRow jRem vNew)

private noncomputable def updateSweep1Run {S N : ℕ} (jRem : Fin S)
    (st : Matrix (Fin S) (Fin S) ℝ × Matrix (Fin S) (Fin N) ℝ) :=
  runSteps (min N (jRem : ℕ))
    (fun k hk s ↦ givensRowAnnihilateMatrix s.2
      ⟨k, lt_of_lt_of_le (by omega) jRem.isLt.le⟩ jRem ⟨k, by omega⟩) st

private noncomputable def updateSweep2Run {S N : ℕ} (hNS : N < S) (j₀ : ℕ) (hj₀ : j₀ ≤ N)
    (st : Matrix (Fin S) (Fin S) ℝ × Matrix (Fin S) (Fin N) ℝ) :=
  runSteps (N - j₀)
    (fun k hk s ↦ givensRowAnnihilateMatrix s.2
      ⟨j₀ + k, by omega⟩ ⟨j₀ + k + 1, by omega⟩ ⟨j₀ + k, by omega⟩) st

/-- Full Givens QR row replacement (`\eqref{eq:qr-downdate}`, `\eqref{eq:qr-update}`,
`supp_content.tex:32-53`): downdates row `jRem`, inserts the new row `vNew` with
$(\mathbf{Q}_{\mathrm{mid}})_{j_{\mathrm{rem}}, j_{\mathrm{rem}}} = 1$, and restores upper
trapezoidality of $\mathbf{R}$ via $N$ planar Givens rotations when $N < S$. -/
noncomputable def givensRowReplaceQR {S N : ℕ} (hNS : N < S)
    (Q : Matrix (Fin S) (Fin S) ℝ) (R : Matrix (Fin S) (Fin N) ℝ)
    (jRem : Fin S) (vNew : Fin N → ℝ) :
    Matrix (Fin S) (Fin S) ℝ × Matrix (Fin S) (Fin N) ℝ :=
  let mid := resetDowndatePair (givensRowDowndate Q R jRem) jRem vNew
  (updateSweep2Run hNS (min N (jRem : ℕ)) (Nat.min_le_left _ _)
    (updateSweep1Run jRem mid).1).1

/-- Exact sequence of $N$ planar Givens rotation matrices executed in the update phase
(`\eqref{eq:qr-update}`, `supp_content.tex:44-53`). -/
noncomputable def givensUpdateRotations {S N : ℕ} (hNS : N < S)
    (Q : Matrix (Fin S) (Fin S) ℝ) (R : Matrix (Fin S) (Fin N) ℝ)
    (jRem : Fin S) (vNew : Fin N → ℝ) : List (Matrix (Fin S) (Fin S) ℝ) :=
  let mid := resetDowndatePair (givensRowDowndate Q R jRem) jRem vNew
  let u1 := updateSweep1Run jRem mid
  u1.2 ++ (updateSweep2Run hNS (min N (jRem : ℕ)) (Nat.min_le_left _ _) u1.1).2

private lemma updateSweep1Run_spec {S N : ℕ} (jRem : Fin S)
    (st : Matrix (Fin S) (Fin S) ℝ × Matrix (Fin S) (Fin N) ℝ) :
    let res := updateSweep1Run jRem st
    res.2.length = min N (jRem : ℕ) ∧ (∀ G ∈ res.2, IsPlanarGivensRotation G) ∧
      res.2.foldl (fun s G ↦ applyGivensQR G s) st = res.1 ∧
      (st.1 ∈ Matrix.unitaryGroup (Fin S) ℝ →
        res.1.1 ∈ Matrix.unitaryGroup (Fin S) ℝ ∧ res.1.1 * res.1.2 = st.1 * st.2) := by
  refine runSteps_spec _ _ (fun k hk s ↦ (applyGivensRow_step ?_ _ s).1) st
  intro h; have hv := congrArg Fin.val h; dsimp at hv; omega

private lemma updateSweep2Run_spec {S N : ℕ} (hNS : N < S) (j₀ : ℕ) (hj₀ : j₀ ≤ N)
    (st : Matrix (Fin S) (Fin S) ℝ × Matrix (Fin S) (Fin N) ℝ) :
    let res := updateSweep2Run hNS j₀ hj₀ st
    res.2.length = N - j₀ ∧ (∀ G ∈ res.2, IsPlanarGivensRotation G) ∧
      res.2.foldl (fun s G ↦ applyGivensQR G s) st = res.1 ∧
      (st.1 ∈ Matrix.unitaryGroup (Fin S) ℝ →
        res.1.1 ∈ Matrix.unitaryGroup (Fin S) ℝ ∧ res.1.1 * res.1.2 = st.1 * st.2) := by
  refine runSteps_spec _ _ (fun k hk s ↦ (applyGivensRow_step ?_ _ s).1) st
  intro h; have hv := congrArg Fin.val h; dsimp at hv; omega

/-- Matrix-product factorization and exact count ($N$) of planar Givens rotations in the update
phase (`\eqref{eq:qr-update}`). -/
theorem givensUpdateRotations_spec {S N : ℕ} (hNS : N < S)
    (Q : Matrix (Fin S) (Fin S) ℝ) (R : Matrix (Fin S) (Fin N) ℝ)
    (jRem : Fin S) (vNew : Fin N → ℝ) :
    let Q_down := (givensRowDowndate Q R jRem).1
    let R_down := (givensRowDowndate Q R jRem).2
    let Q_mid := Q_down.updateRow jRem (fun c ↦ if c = jRem then 1 else Q_down jRem c)
    let R_mid := R_down.updateRow jRem vNew
    (givensUpdateRotations hNS Q R jRem vNew).length = N ∧
      (∀ G ∈ givensUpdateRotations hNS Q R jRem vNew, IsPlanarGivensRotation G) ∧
      givensRowReplaceQR hNS Q R jRem vNew =
        (Q_mid * ((givensUpdateRotations hNS Q R jRem vNew).map Matrix.transpose).prod,
          (givensUpdateRotations hNS Q R jRem vNew).reverse.prod * R_mid) := by
  rcases updateSweep1Run_spec jRem
    (resetDowndatePair (givensRowDowndate Q R jRem) jRem vNew) with ⟨hl1, hp1, hf1, _⟩
  rcases updateSweep2Run_spec hNS (min N (jRem : ℕ)) (Nat.min_le_left _ _)
    (updateSweep1Run jRem (resetDowndatePair (givensRowDowndate Q R jRem) jRem vNew)).1 with
    ⟨hl2, hp2, hf2, _⟩
  refine ⟨?_, fun G hG ↦ (List.mem_append.mp hG).elim (hp1 G) (hp2 G), ?_⟩
  · dsimp only [givensUpdateRotations]
    rw [List.length_append, hl1, hl2]
    omega
  · dsimp only [givensRowReplaceQR, givensUpdateRotations, resetDowndatePair] at hf1 hf2 ⊢
    rw [← hf2, ← hf1, ← List.foldl_append, foldl_applyGivensQR]

private lemma resetDowndatePair_props {S N : ℕ} {A : Matrix (Fin S) (Fin N) ℝ}
    {Q : Matrix (Fin S) (Fin S) ℝ} {R : Matrix (Fin S) (Fin N) ℝ}
    (hQR : IsFullQRFactorization A Q R) (jRem : Fin S) (vNew : Fin N → ℝ) :
    let mid := resetDowndatePair (givensRowDowndate Q R jRem) jRem vNew
    mid.1 ∈ Matrix.unitaryGroup (Fin S) ℝ ∧ mid.1 * mid.2 = A.updateRow jRem vNew ∧
      (∀ (r : Fin S) (col : Fin N), (r : ℕ) < (jRem : ℕ) → (col : ℕ) < (r : ℕ) →
        mid.2 r col = 0) ∧
      (∀ (r : Fin S) (col : Fin N), (jRem : ℕ) < (r : ℕ) → (col : ℕ) + 1 < (r : ℕ) →
        mid.2 r col = 0) := by
  rcases downdate_core_props hQR jRem with ⟨hQd, hmuld, hrc, hpm, _, hRlt, hRgt⟩
  let d : Fin S → ℝ := Function.update (fun _ ↦ 1) jRem ((givensRowDowndate Q R jRem).1 jRem jRem)
  have hd_sq : ∀ i : Fin S, d i * d i = 1 := fun i ↦ by
    by_cases hi : i = jRem
    · subst hi; simp only [d, Function.update_self]; rcases hpm with h | h <;> simp [h]
    · simp [d, hi]
  have hD : Matrix.diagonal d ∈ Matrix.unitaryGroup (Fin S) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff', star_real_matrix_eq_transpose, Matrix.diagonal_transpose,
      Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := Fin S) (α := ℝ) with i
    exact hd_sq i
  have hQmid_eq : (resetDowndatePair (givensRowDowndate Q R jRem) jRem vNew).1 =
      (givensRowDowndate Q R jRem).1 * Matrix.diagonal d := by
    ext r c
    rw [Matrix.mul_diagonal]
    dsimp only [resetDowndatePair]
    by_cases hr : r = jRem <;> by_cases hc : c = jRem
    · rw [hr, hc]
      simp only [Matrix.updateRow_self, ↓reduceIte]
      simpa [d] using (hd_sq jRem).symm
    · rw [hr]
      simp [Matrix.updateRow_self, hc, (hrc c hc).1]
    · rw [hc]
      simp [Matrix.updateRow_ne hr, (hrc r hr).2]
    · simp [Matrix.updateRow_ne hr, d, hc]
  refine ⟨hQmid_eq ▸ Submonoid.mul_mem _ hQd hD, ?_, ?_, ?_⟩
  · ext r col
    dsimp only [resetDowndatePair]
    by_cases hr : r = jRem
    · rw [hr, Matrix.updateRow_self, Matrix.mul_apply, Finset.sum_eq_single jRem]
      · simp
      · intro l _ hlne; simp [Matrix.updateRow_self, hlne, (hrc l hlne).1]
      · intro hm; exact False.elim (hm (Finset.mem_univ jRem))
    · have hm : ((givensRowDowndate Q R jRem).1 * (givensRowDowndate Q R jRem).2) r col =
          A r col := by rw [hmuld]
      rw [Matrix.updateRow_ne hr, ← hm, Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      by_cases hl : l = jRem
      · subst hl; simp [Matrix.updateRow_ne hr, (hrc r hr).2]
      · simp [Matrix.updateRow_ne hr, Matrix.updateRow_ne hl]
  · intro r col hr hcr
    dsimp only [resetDowndatePair]
    rw [Matrix.updateRow_ne (Fin.ne_of_lt hr)]
    exact hRlt r col hr hcr
  · intro r col hr hcr
    dsimp only [resetDowndatePair]
    rw [Matrix.updateRow_ne (Fin.ne_of_lt hr).symm]
    exact hRgt r col hr hcr

/-- Full QR correctness of `givensRowReplaceQR` (`\eqref{eq:qr-update}`,
`contents.tex:266-289`): replacing row `jRem` of $\mathbf{A}$ with `vNew` produces a valid full
QR factorization of `A.updateRow jRem vNew` (`Matrix.of (Function.update A jRem vNew)`). -/
theorem givensRowReplaceQR_spec {S N : ℕ} (hNS : N < S) {A : Matrix (Fin S) (Fin N) ℝ}
    {Q : Matrix (Fin S) (Fin S) ℝ} {R : Matrix (Fin S) (Fin N) ℝ}
    (hQR : IsFullQRFactorization A Q R) (jRem : Fin S) (vNew : Fin N → ℝ) :
    IsFullQRFactorization (A.updateRow jRem vNew)
      (givensRowReplaceQR hNS Q R jRem vNew).1
      (givensRowReplaceQR hNS Q R jRem vNew).2 := by
  rcases resetDowndatePair_props hQR jRem vNew with ⟨hQmid, hmul_mid, hRlt0, hRgt0⟩
  let mid := resetDowndatePair (givensRowDowndate Q R jRem) jRem vNew
  let j₀ := min N (jRem : ℕ)
  have hInvU1 :
      let u1 := (updateSweep1Run jRem mid).1
      (∀ (r : Fin S) (col : Fin N), (r : ℕ) ≤ j₀ → (col : ℕ) < (r : ℕ) → u1.2 r col = 0) ∧
        (∀ (r : Fin S) (col : Fin N), j₀ < (r : ℕ) → (col : ℕ) + 1 < (r : ℕ) →
          u1.2 r col = 0) := by
    have hraw := runSteps_invariant j₀
      (fun k hk s ↦ givensRowAnnihilateMatrix s.2
        ⟨k, lt_of_lt_of_le (by dsimp [j₀] at hk; omega) jRem.isLt.le⟩
        jRem ⟨k, by dsimp [j₀] at hk; omega⟩) mid
      (fun k st ↦
        (∀ (r : Fin S) (col : Fin N), (r : ℕ) < (jRem : ℕ) → (col : ℕ) < (r : ℕ) →
          st.2 r col = 0) ∧
        (∀ col : Fin N, (col : ℕ) < k → st.2 jRem col = 0) ∧
        (∀ (r : Fin S) (col : Fin N), (jRem : ℕ) < (r : ℕ) → (col : ℕ) + 1 < (r : ℕ) →
          st.2 r col = 0))
      ⟨hRlt0, fun _ h ↦ absurd h (Nat.not_lt_zero _), hRgt0⟩
      (fun k hk st ⟨hRlt, hRj, hRgt⟩ ↦ by
        let piv : Fin S := ⟨k, lt_of_lt_of_le (by dsimp [j₀] at hk; omega) jRem.isLt.le⟩
        let col₀ : Fin N := ⟨k, by dsimp [j₀] at hk; omega⟩
        have hpne : piv ≠ jRem := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp [piv] at hv; dsimp [j₀] at hk; omega
        rcases applyGivensRow_step hpne col₀ st with ⟨_, hRtgt, hR00, hRoth⟩
        refine ⟨fun r col hr hcr ↦ ?_, fun col hcol ↦ ?_, fun r col hr hcr ↦ ?_⟩
        · have hrj : r ≠ jRem := Fin.ne_of_lt hr
          by_cases hrp : r = piv
          · subst hrp
            exact (hR00 col (hRlt piv col hr hcr)
              (hRj col (by dsimp [piv] at hcr; exact hcr))).1
          · exact (hRoth r col hrp hrj).trans (hRlt r col hr hcr)
        · by_cases hck : col = col₀
          · subst hck; exact hRtgt
          · have hlt_k : (col : ℕ) < k := by
              have hne_v : (col : ℕ) ≠ k := fun h ↦ hck (Fin.ext h)
              omega
            exact (hR00 col (hRlt piv col (by dsimp [piv, j₀] at hk ⊢; omega) hlt_k)
              (hRj col hlt_k)).2
        · have hrj : r ≠ jRem := (Fin.ne_of_lt hr).symm
          have hrp : r ≠ piv := fun h ↦ by subst h; dsimp [piv] at hr; dsimp [j₀] at hk; omega
          exact (hRoth r col hrp hrj).trans (hRgt r col hr hcr))
    rcases hraw with ⟨hRlt, hRj, hRgt⟩
    refine ⟨fun r col hr hcr ↦ ?_, fun r col hr hcr ↦ ?_⟩
    · by_cases hrlt : (r : ℕ) < (jRem : ℕ)
      · exact hRlt r col hrlt hcr
      · have hreq : r = jRem := Fin.ext (by dsimp [j₀] at hr; omega)
        subst hreq; exact hRj col (lt_of_lt_of_le hcr hr)
    · have hcN := col.isLt
      rcases lt_trichotomy (r : ℕ) (jRem : ℕ) with hrlt | hreq | hrgt
      · exact hRlt r col hrlt (by omega)
      · have hreq' : r = jRem := Fin.ext hreq
        subst hreq'; exact hRj col (by dsimp [j₀] at hr ⊢; omega)
      · exact hRgt r col hrgt hcr
  rcases hInvU1 with ⟨hI1, hI2⟩
  have hInvU2 :
      let u2 := givensRowReplaceQR hNS Q R jRem vNew
      (∀ (r : Fin S) (col : Fin N), (r : ℕ) ≤ N → (col : ℕ) < (r : ℕ) → u2.2 r col = 0) ∧
        (∀ (r : Fin S) (col : Fin N), N < (r : ℕ) → (col : ℕ) + 1 < (r : ℕ) →
          u2.2 r col = 0) := by
    have hraw := runSteps_invariant (N - j₀)
      (fun k hk s ↦ givensRowAnnihilateMatrix s.2
        ⟨j₀ + k, by dsimp [j₀] at hk ⊢; omega⟩
        ⟨j₀ + k + 1, by dsimp [j₀] at hk ⊢; omega⟩
        ⟨j₀ + k, by dsimp [j₀] at hk ⊢; omega⟩) (updateSweep1Run jRem mid).1
      (fun k st ↦
        (∀ (r : Fin S) (col : Fin N), (r : ℕ) ≤ j₀ + k → (col : ℕ) < (r : ℕ) →
          st.2 r col = 0) ∧
        (∀ (r : Fin S) (col : Fin N), j₀ + k < (r : ℕ) → (col : ℕ) + 1 < (r : ℕ) →
          st.2 r col = 0))
      ⟨by simpa using hI1, by simpa using hI2⟩
      (fun k hk st ⟨hTop, hBot⟩ ↦ by
        let piv : Fin S := ⟨j₀ + k, by dsimp [j₀] at hk ⊢; omega⟩
        let tgt : Fin S := ⟨j₀ + k + 1, by dsimp [j₀] at hk ⊢; omega⟩
        let col₀ : Fin N := ⟨j₀ + k, by dsimp [j₀] at hk ⊢; omega⟩
        have hpne : piv ≠ tgt := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp [piv, tgt] at hv; omega
        rcases applyGivensRow_step hpne col₀ st with ⟨_, hRtgt, hR00, hRoth⟩
        refine ⟨fun r col hr hcr ↦ ?_, fun r col hr hcr ↦ ?_⟩
        · by_cases hrt : r = tgt
          · subst hrt
            by_cases hck : col = col₀
            · subst hck; exact hRtgt
            · have hlt_k : (col : ℕ) < j₀ + k := by
                have hne_v : (col : ℕ) ≠ j₀ + k := fun h ↦ hck (Fin.ext h)
                dsimp [tgt] at hcr; omega
              exact (hR00 col (hTop piv col (by dsimp [piv]; omega) hlt_k)
                (hBot tgt col (by dsimp [tgt]; omega) (by dsimp [tgt]; omega))).2
          · by_cases hrp : r = piv
            · subst hrp
              exact (hR00 col (hTop piv col (by dsimp [piv]; omega) hcr)
                (hBot tgt col (by dsimp [tgt]; omega) (by dsimp [piv, tgt] at hcr ⊢; omega))).1
            · have hle_k : (r : ℕ) ≤ j₀ + k := by
                have hne_v : (r : ℕ) ≠ j₀ + k + 1 := fun h ↦ hrt (Fin.ext h)
                omega
              exact (hRoth r col hrp hrt).trans (hTop r col hle_k hcr)
        · have hrp : r ≠ piv := fun h ↦ by subst h; dsimp [piv] at hr; omega
          have hrt : r ≠ tgt := fun h ↦ by subst h; dsimp [tgt] at hr; omega
          exact (hRoth r col hrp hrt).trans (hBot r col (by omega) hcr))
    have hadd : j₀ + (N - j₀) = N := by dsimp [j₀]; omega
    simpa [givensRowReplaceQR, updateSweep2Run, j₀, hadd] using hraw
  rcases hInvU2 with ⟨hTopN, hBotN⟩
  rcases (updateSweep1Run_spec jRem mid).2.2.2 hQmid with ⟨hQu1, hmulu1⟩
  rcases (updateSweep2Run_spec hNS j₀ (Nat.min_le_left _ _)
    (updateSweep1Run jRem mid).1).2.2.2 hQu1 with ⟨hQout, hmulout⟩
  refine isFullQRFactorization_iff.mpr ⟨hQout, Matrix.isUpperTrapezoidal_iff.mpr fun r col hcr ↦ ?_,
    (hmulout.trans (hmulu1.trans hmul_mid)).symm⟩
  by_cases hrN : (r : ℕ) ≤ N
  · exact hTopN r col hrN hcr
  · have hcN := col.isLt
    exact hBotN r col (by omega) (by omega)

/-- Supplementary Algorithm S1 (`\label{alg:gud}`, `supp_content.tex:23-56`): given a full QR
factorization of an $(N + k) \times N$ row-sketched submatrix ($k \geq 1$), replaces row `jRem`
with row `iNew` of $\mathbf{V}$ via `givensRowReplaceQR` and extracts column $N$ (`0`-indexed) of
the updated orthogonal factor $\mathbf{Q}'$ as a unit cokernel vector. -/
noncomputable def givensRowUpDowndate {M N k : ℕ} (hk : 1 ≤ k) (V : Matrix (Fin M) (Fin N) ℝ)
    (Q : Matrix (Fin (N + k)) (Fin (N + k)) ℝ) (R : Matrix (Fin (N + k)) (Fin N) ℝ)
    (jRem : Fin (N + k)) (iNew : Fin M) :
    Matrix (Fin (N + k)) (Fin (N + k)) ℝ × Matrix (Fin (N + k)) (Fin N) ℝ × (Fin (N + k) → ℝ) :=
  let hNS : N < N + k := Nat.lt_add_of_pos_right hk
  let qr := givensRowReplaceQR hNS Q R jRem (V iNew)
  (qr.1, qr.2, qrCokernelVec qr.1 ⟨N, hNS⟩)

/-- Definitional unfolding of `givensRowUpDowndate`. -/
theorem givensRowUpDowndate_def {M N k : ℕ} (hk : 1 ≤ k) (V : Matrix (Fin M) (Fin N) ℝ)
    (Q : Matrix (Fin (N + k)) (Fin (N + k)) ℝ) (R : Matrix (Fin (N + k)) (Fin N) ℝ)
    (jRem : Fin (N + k)) (iNew : Fin M) :
    givensRowUpDowndate hk V Q R jRem iNew =
      ((givensRowReplaceQR (Nat.lt_add_of_pos_right hk) Q R jRem (V iNew)).1,
        (givensRowReplaceQR (Nat.lt_add_of_pos_right hk) Q R jRem (V iNew)).2,
        qrCokernelVec (givensRowReplaceQR (Nat.lt_add_of_pos_right hk) Q R jRem (V iNew)).1
          ⟨N, Nat.lt_add_of_pos_right hk⟩) := by
  rfl

/-- Combined list of all planar Givens rotation matrices executed across both the downdate and
update phases of `givensRowUpDowndate` (`supp_content.tex:32-53`). -/
noncomputable def givensUpDowndateRotations {M N k : ℕ} (hk : 1 ≤ k)
    (V : Matrix (Fin M) (Fin N) ℝ) (Q : Matrix (Fin (N + k)) (Fin (N + k)) ℝ)
    (R : Matrix (Fin (N + k)) (Fin N) ℝ) (jRem : Fin (N + k)) (iNew : Fin M) :
    List (Matrix (Fin (N + k)) (Fin (N + k)) ℝ) :=
  givensDowndateRotations Q R jRem ++
    givensUpdateRotations (Nat.lt_add_of_pos_right hk) Q R jRem (V iNew)

/-- Definitional unfolding of `givensUpDowndateRotations`. -/
theorem givensUpDowndateRotations_def {M N k : ℕ} (hk : 1 ≤ k)
    (V : Matrix (Fin M) (Fin N) ℝ) (Q : Matrix (Fin (N + k)) (Fin (N + k)) ℝ)
    (R : Matrix (Fin (N + k)) (Fin N) ℝ) (jRem : Fin (N + k)) (iNew : Fin M) :
    givensUpDowndateRotations hk V Q R jRem iNew =
      givensDowndateRotations Q R jRem ++
        givensUpdateRotations (Nat.lt_add_of_pos_right hk) Q R jRem (V iNew) := by
  rfl

/-- Main correctness and Givens rotation count specification of Supplementary Algorithm S1
(`\label{alg:gud}`, `supp_content.tex:23-56`): given a full QR factorization of
`V.submatrix idx id` on $S = N + k$ ($k \geq 1$), replacing `idx jRem` with `iNew` yields a full
QR factorization of `V.submatrix (Function.update idx jRem iNew) id`, a unit cokernel vector in
$\ker((\mathbf{V}_{T'*})^T)$, and executes $(N + k - 1) + N = 2N + k - 1$ genuine planar Givens
rotations. -/
theorem givensRowUpDowndate_spec {M N k : ℕ} (hk : 1 ≤ k) (V : Matrix (Fin M) (Fin N) ℝ)
    (idx : Fin (N + k) → Fin M) {Q : Matrix (Fin (N + k)) (Fin (N + k)) ℝ}
    {R : Matrix (Fin (N + k)) (Fin N) ℝ}
    (hQR : IsFullQRFactorization (V.submatrix idx id) Q R)
    (jRem : Fin (N + k)) (iNew : Fin M) :
    let out := givensRowUpDowndate hk V Q R jRem iNew
    let idx' := Function.update idx jRem iNew
    let Gs := givensUpDowndateRotations hk V Q R jRem iNew
    IsFullQRFactorization (V.submatrix idx' id) out.1 out.2.1 ∧
      out.2.2 = qrCokernelVec out.1 ⟨N, Nat.lt_add_of_pos_right hk⟩ ∧
      ((V.submatrix idx' id)ᵀ *ᵥ out.2.2 = 0 ∧
        (∑ r : Fin (N + k), out.2.2 r ^ 2) = 1 ∧ out.2.2 ≠ 0) ∧
      (∀ G ∈ Gs, IsPlanarGivensRotation G) ∧
      (givensDowndateRotations Q R jRem).length = N + k - 1 ∧
      (givensUpdateRotations (Nat.lt_add_of_pos_right hk) Q R jRem (V iNew)).length = N ∧
      Gs.length = (N + k - 1) + N ∧ (N + k - 1) + N = 2 * N + k - 1 := by
  have hNS : N < N + k := Nat.lt_add_of_pos_right hk
  have hsub_eq : V.submatrix (Function.update idx jRem iNew) id =
      (V.submatrix idx id).updateRow jRem (V iNew) := by
    ext r col
    by_cases hr : r = jRem
    · subst hr; simp
    · simp [Matrix.updateRow_ne hr, Function.update_of_ne hr]
  have hQR' : IsFullQRFactorization (V.submatrix (Function.update idx jRem iNew) id)
      (givensRowUpDowndate hk V Q R jRem iNew).1
      (givensRowUpDowndate hk V Q R jRem iNew).2.1 := by
    rw [hsub_eq, givensRowUpDowndate_def]
    exact givensRowReplaceQR_spec hNS hQR jRem (V iNew)
  have hker := qrCokernelVec_mem_ker_transpose hQR' (q := ⟨N, hNS⟩) le_rfl
  rcases givensDowndateRotations_spec Q R jRem with ⟨hld, hpd, _⟩
  rcases givensUpdateRotations_spec hNS Q R jRem (V iNew) with ⟨hlu, hpu, _⟩
  refine ⟨hQR', rfl, hker, ?_, hld, hlu, ?_, by omega⟩
  · intro G hG
    rw [givensUpDowndateRotations_def, List.mem_append] at hG
    exact hG.elim (hpd G) (hpu G)
  · rw [givensUpDowndateRotations_def, List.length_append, hld, hlu]

/-- When `idx` is injective and `iNew ∉ Set.range idx` (`i_new ∈ [M] \ T` in
`supp_content.tex:26`), `Function.update idx jRem iNew` remains injective and zero-extending the
output cokernel vector of `givensRowUpDowndate` yields a nonzero vector in $\ker(\mathbf{V}^T)$. -/
theorem givensRowUpDowndate_zeroExtend_mem_ker_transpose {M N k : ℕ} (hk : 1 ≤ k)
    (V : Matrix (Fin M) (Fin N) ℝ) {idx : Fin (N + k) → Fin M} (hidx : Function.Injective idx)
    {Q : Matrix (Fin (N + k)) (Fin (N + k)) ℝ} {R : Matrix (Fin (N + k)) (Fin N) ℝ}
    (hQR : IsFullQRFactorization (V.submatrix idx id) Q R)
    (jRem : Fin (N + k)) {iNew : Fin M} (hiNew : iNew ∉ Set.range idx) :
    let out := givensRowUpDowndate hk V Q R jRem iNew
    let idx' := Function.update idx jRem iNew
    Function.Injective idx' ∧
      zeroExtendSubvec idx' out.2.2 ≠ 0 ∧ Vᵀ *ᵥ zeroExtendSubvec idx' out.2.2 = 0 := by
  have hinj' : Function.Injective (Function.update idx jRem iNew) := by
    intro a b hab
    by_cases ha : a = jRem <;> by_cases hb : b = jRem
    · rw [ha, hb]
    · subst ha; simp only [Function.update_self, Function.update_of_ne hb] at hab
      exact False.elim (hiNew ⟨b, hab.symm⟩)
    · subst hb; simp only [Function.update_self, Function.update_of_ne ha] at hab
      exact False.elim (hiNew ⟨a, hab⟩)
    · simp only [Function.update_of_ne ha, Function.update_of_ne hb] at hab
      exact hidx hab
  rcases givensRowUpDowndate_spec hk V idx hQR jRem iNew with ⟨_, _, ⟨hker, _, hne⟩, _⟩
  exact ⟨hinj', zeroExtendSubvec_mem_ker_transpose_of_injective V hinj' hker hne⟩

end GivensRowUpdateAndAlgS1

end Papers.arxiv_2510_14916
