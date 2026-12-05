module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ignacio Santamaria, Mohammad Soleymani,
   Eduard Jorswieck, Jesus Gutierrez, "Interference Minimization in Beyond-Diagonal RIS-assisted
   MIMO Interference Channels", arXiv:2503.19547 (v1), https://arxiv.org/abs/2503.19547.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2503_19547.Defs

/-!
# Unconstrained BD-RIS Interference Neutralization (Section III-B, Lemma 1 & Remark 1)

This module formalizes Subsection III-B (`main_2column.tex` lines 286–309) of Santamaria et al.
(`arXiv:2503.19547v1`):
- **Column-major vectorization (`vecMat` / `unvecMat`)** and Frobenius inner-product / norm
  identities.
- **Kronecker quadratic reformulation (`ilCost_eq_quadratic`, Equation (5))**:
  `IL(Θ) = Re tr(T) + Re(r^H Σ r) + 2 Re(r^H s)` where `r = vec(Θ)`,
  `Σ = ∑_{k} ∑_{l ≠ k} (G_l^T G_l^*) ⊗ (F_k^H F_k)`,
  `s = vec(∑_{k} ∑_{l ≠ k} F_k^H H_{lk} G_l)`, and `Re tr(T) = ∑_{k} ∑_{l ≠ k} ‖H_{lk}‖_F^2`.
- **Stacked channel operator (`stackedChannelOp`) and Lemma 1**:
  `IL(Θ) = 0 ↔ stackedChannelOp ch Θ = -fun p ↦ H_{p.1.1, p.1.2}`. Moreover,
  `bdrisGram ch = A^H * A` and `bdrisLinVec ch = A^H * h` for the stacked matrix `A`, giving
  `bdrisLinVec ch ∈ range (bdrisGram ch).mulVecLin` and
  `(bdrisGram ch).rank ≤ min (M^2) (∑_{k} ∑_{l ≠ k} N_{R_k} N_{T_l})`.
  Surjectivity of `stackedChannelOp ch` (equivalently `(bdrisGram ch).rank = ∑_{l ≠ k} N_{R_k}
  N_{T_l}`, forcing `∑_{l ≠ k} N_{R_k} N_{T_l} ≤ M^2`) guarantees existence of an unconstrained
  `Θ` achieving `IL(Θ) = 0` for every direct-link family `H`.
- **Symmetric unconstrained BD-RIS & Remark 1 corollaries**:
  Restricting to the `M(M+1)/2`-dimensional subspace `{Θ // Θ.IsSymm}` gives the bound
  `∑_{l ≠ k} N_{R_k} N_{T_l} ≤ M(M+1)/2`; equal-antenna specialization gives
  `K(K-1) N_R N_T ≤ M^2`; post-precoding/decoding specialization via `projectedChannel` gives
  `∑_{l ≠ k} d_k d_l ≤ M^2`.
- **Rank-deficiency counterexample to the Section III-B / Section V-A sufficiency claim and
  positive realizability witnesses**:
  - `not_surjective_stackedChannelOp_three_user_eight_elem` and
    `rank_bdrisGram_lt_three_user_eight_elem`: for the `(3 × 3, 2)^3` MIMO-IC with `M = 8` from
    Section V-A (`M ≥ 3` and `54 ≤ 64`), `stackedChannelOp` is NEVER surjective and
    `(bdrisGram ch).rank < 54` for EVERY `(F, G)`, because `∑_k N_{R_k} = 9 > 8 = M` and
    `∑_l N_{T_l} = 9 > 8 = M` force nontrivial kernel elements.
  - `exists_realizable_zero_il_three_user_nine_elem` (pre-precoding with `M = 9`) and
    `exists_realizable_zero_il_three_user_eight_elem_streams` (post-precoding `d = 2` with
    `M = 8`, Remark 1): explicit full-rank `(F, G)` realizations achieving `IL(Θ) = 0` for
    every direct-link family `H`.
-/

public section

noncomputable section

open scoped ComplexOrder Kronecker Matrix

namespace Papers.arxiv_2503_19547

/-! ### 1. Column-Major Vectorization and Unvectorization -/

/-- Column-major vectorization `vec(A)` stacking columns of `A : Matrix (Fin m) (Fin n) ℂ`
so that `vecMat A (j, i) = A i j`. -/
def vecMat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) : Fin n × Fin m → ℂ :=
  fun p ↦ A p.2 p.1

theorem vecMat_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    vecMat A = fun p ↦ A p.2 p.1 := by
  unfold vecMat; rfl

@[simp]
theorem vecMat_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (j : Fin n) (i : Fin m) :
    vecMat A (j, i) = A i j := by
  rw [vecMat_def]

/-- Inverse column-major unvectorization reconstructing `Matrix (Fin m) (Fin n) ℂ`. -/
def unvecMat {m n : ℕ} (v : Fin n × Fin m → ℂ) : Matrix (Fin m) (Fin n) ℂ :=
  Matrix.of fun i j ↦ v (j, i)

theorem unvecMat_def {m n : ℕ} (v : Fin n × Fin m → ℂ) :
    unvecMat v = Matrix.of fun i j ↦ v (j, i) := by
  unfold unvecMat; rfl

@[simp]
theorem unvecMat_apply {m n : ℕ} (v : Fin n × Fin m → ℂ) (i : Fin m) (j : Fin n) :
    unvecMat v i j = v (j, i) := by
  rw [unvecMat_def]; rfl

@[simp]
theorem unvecMat_vecMat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    unvecMat (vecMat A) = A := by
  ext i j
  simp

@[simp]
theorem vecMat_unvecMat {m n : ℕ} (v : Fin n × Fin m → ℂ) :
    vecMat (unvecMat v) = v := by
  ext ⟨j, i⟩
  simp

/-- `vecMat` as a `ℂ`-linear equivalence between `Matrix (Fin m) (Fin n) ℂ` and
`Fin n × Fin m → ℂ`. -/
def vecMatLinearEquiv (m n : ℕ) :
    Matrix (Fin m) (Fin n) ℂ ≃ₗ[ℂ] (Fin n × Fin m → ℂ) where
  toFun := vecMat
  invFun := unvecMat
  left_inv := unvecMat_vecMat
  right_inv := vecMat_unvecMat
  map_add' A B := by
    ext ⟨j, i⟩
    simp
  map_smul' c A := by
    ext ⟨j, i⟩
    simp

@[simp]
theorem vecMatLinearEquiv_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    vecMatLinearEquiv m n A = vecMat A := by
  unfold vecMatLinearEquiv; rfl

@[simp]
theorem vecMatLinearEquiv_symm_apply {m n : ℕ} (v : Fin n × Fin m → ℂ) :
    (vecMatLinearEquiv m n).symm v = unvecMat v := by
  unfold vecMatLinearEquiv; rfl

/-- Squared Frobenius norm of `A` equals the squared Euclidean norm `∑ p, ‖vecMat A p‖^2`. -/
theorem sqFrobeniusNorm_eq_vecMat_normSq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    sqFrobeniusNorm A = ∑ p : Fin n × Fin m, ‖vecMat A p‖ ^ 2 := by
  rw [sqFrobeniusNorm_eq_sum, Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [vecMat_apply]

/-- `vec(A * Θ * B^H) = ((B.map star) ⊗ₖ A) *ᵥ vec(Θ)` (Roth's column-major identity). -/
theorem vecMat_mul_mul_conjTranspose {r s m n : ℕ}
    (A : Matrix (Fin r) (Fin m) ℂ) (Θ : Matrix (Fin m) (Fin n) ℂ)
    (B : Matrix (Fin s) (Fin n) ℂ) :
    vecMat (A * Θ * Bᴴ) = (B.map star ⊗ₖ A) *ᵥ vecMat Θ := by
  ext ⟨j, i⟩
  simp only [vecMat_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec,
    dotProduct, Matrix.kroneckerMap_apply, Matrix.map_apply, Fintype.sum_prod_type,
    RCLike.star_def, Finset.sum_mul]
  simp only [mul_comm, mul_left_comm, mul_assoc]

/-! ### 2. Kronecker Quadratic Reformulation (Equation (5)) -/

/-- Direct-link Gram matrix `H_{lk}^H H_{lk}` (Equation (5), `T = ∑_{k} ∑_{l ≠ k} H_{lk}^H H_{lk}`).
-/
def directGram {K M : ℕ} {N_T N_R : Fin K → ℕ} (ch : BDRISChannel K M N_T N_R)
    (l k : Fin K) : Matrix (Fin (N_T l)) (Fin (N_T l)) ℂ :=
  (ch.H l k)ᴴ * ch.H l k

theorem directGram_def {K M : ℕ} {N_T N_R : Fin K → ℕ}
    (ch : BDRISChannel K M N_T N_R) (l k : Fin K) :
    directGram ch l k = (ch.H l k)ᴴ * ch.H l k := by
  unfold directGram; rfl

/-- Constant term
`Re tr(T) = ∑_{k} ∑_{l ≠ k} ‖H_{lk}‖_F^2 = Re(∑_{k} ∑_{l ≠ k} tr(H_{lk}^H H_{lk}))` in Eq. (5).
-/
def directIlConst {K M : ℕ} {N_T N_R : Fin K → ℕ} (ch : BDRISChannel K M N_T N_R) : ℝ :=
  ∑ k : Fin K, ∑ l ∈ Finset.univ.erase k, sqFrobeniusNorm (ch.H l k)

theorem directIlConst_def {K M : ℕ} {N_T N_R : Fin K → ℕ} (ch : BDRISChannel K M N_T N_R) :
    directIlConst ch = ∑ k : Fin K, ∑ l ∈ Finset.univ.erase k, sqFrobeniusNorm (ch.H l k) := by
  unfold directIlConst; rfl

theorem directIlConst_eq_re_sum_trace {K M : ℕ} {N_T N_R : Fin K → ℕ}
    (ch : BDRISChannel K M N_T N_R) :
    directIlConst ch =
      Complex.re (∑ k : Fin K, ∑ l ∈ Finset.univ.erase k, (directGram ch l k).trace) := by
  simp only [directIlConst_def, directGram_def, sqFrobeniusNorm_def, Complex.re_sum]

theorem directIlConst_eq_ilCost_zero {K M : ℕ} {N_T N_R : Fin K → ℕ}
    (ch : BDRISChannel K M N_T N_R) :
    directIlConst ch = ch.ilCost 0 := by
  simp [directIlConst_def, BDRISChannel.ilCost_def]

/-- Kronecker quadratic matrix `Σ = ∑_{k} ∑_{l ≠ k} (G_l^T * G_l^*) ⊗ (F_k^H * F_k)`
in Equation (5). -/
def bdrisGram {K M : ℕ} {N_T N_R : Fin K → ℕ} (ch : BDRISChannel K M N_T N_R) :
    Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ :=
  ∑ k : Fin K, ∑ l ∈ Finset.univ.erase k,
    ((ch.G l)ᵀ * (ch.G l).map star) ⊗ₖ ((ch.F k)ᴴ * ch.F k)

theorem bdrisGram_def {K M : ℕ} {N_T N_R : Fin K → ℕ} (ch : BDRISChannel K M N_T N_R) :
    bdrisGram ch =
      ∑ k : Fin K, ∑ l ∈ Finset.univ.erase k,
        ((ch.G l)ᵀ * (ch.G l).map star) ⊗ₖ ((ch.F k)ᴴ * ch.F k) := by
  unfold bdrisGram; rfl

/-- Linear term vector `s = vec(∑_{k} ∑_{l ≠ k} F_k^H * H_{lk} * G_l)` in Equation (5). -/
def bdrisLinVec {K M : ℕ} {N_T N_R : Fin K → ℕ} (ch : BDRISChannel K M N_T N_R) :
    Fin M × Fin M → ℂ :=
  vecMat (∑ k : Fin K, ∑ l ∈ Finset.univ.erase k, (ch.F k)ᴴ * ch.H l k * ch.G l)

theorem bdrisLinVec_def {K M : ℕ} {N_T N_R : Fin K → ℕ} (ch : BDRISChannel K M N_T N_R) :
    bdrisLinVec ch =
      vecMat (∑ k : Fin K, ∑ l ∈ Finset.univ.erase k, (ch.F k)ᴴ * ch.H l k * ch.G l) := by
  unfold bdrisLinVec; rfl

/-- Index set `{p : Fin K × Fin K // p.1 ≠ p.2}` of interfering transmitter-receiver pairs
`(l, k)` with `l ≠ k`. -/
abbrev InterfPair (K : ℕ) :=
  {p : Fin K × Fin K // p.1 ≠ p.2}

/-- Row index type `Σ p : InterfPair K, Fin (N_T p.1.1) × Fin (N_R p.1.2)` for the stacked
vectorized channel matrix. -/
abbrev StackedRowIdx {K : ℕ} (N_T N_R : Fin K → ℕ) :=
  Σ p : InterfPair K, Fin (N_T p.1.1) × Fin (N_R p.1.2)

/-- Stacked channel matrix `A` whose block row for `p = (l, k)` (`l ≠ k`) is
`(G_l.map star) ⊗ₖ F_k`, so that `A *ᵥ vec(Θ)` stacks `vec(F_k * Θ * G_l^H)`. -/
def stackedChannelMatrix {K M : ℕ} {N_T N_R : Fin K → ℕ} (ch : BDRISChannel K M N_T N_R) :
    Matrix (StackedRowIdx N_T N_R) (Fin M × Fin M) ℂ :=
  Matrix.of fun ⟨p, r⟩ q ↦ ((ch.G p.1.1).map star ⊗ₖ ch.F p.1.2) r q

theorem stackedChannelMatrix_apply {K M : ℕ} {N_T N_R : Fin K → ℕ}
    (ch : BDRISChannel K M N_T N_R) (p : InterfPair K)
    (r : Fin (N_T p.1.1) × Fin (N_R p.1.2)) (q : Fin M × Fin M) :
    stackedChannelMatrix ch ⟨p, r⟩ q = ((ch.G p.1.1).map star ⊗ₖ ch.F p.1.2) r q := by
  unfold stackedChannelMatrix; rfl

private lemma conjTranspose_map_star_eq_transpose {m n : ℕ}
    (G : Matrix (Fin m) (Fin n) ℂ) :
    (G.map star)ᴴ = Gᵀ := by
  ext i j
  simp

private lemma singlePair_kronecker_conjTranspose_mul_self {r s m n : ℕ}
    (F : Matrix (Fin r) (Fin m) ℂ) (G : Matrix (Fin s) (Fin n) ℂ) :
    (G.map star ⊗ₖ F)ᴴ * (G.map star ⊗ₖ F) = (Gᵀ * G.map star) ⊗ₖ (Fᴴ * F) := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    conjTranspose_map_star_eq_transpose]

private lemma sum_interfPair_eq_sum_erase {α : Type*} [AddCommMonoid α] {K : ℕ}
    (f : Fin K → Fin K → α) :
    (∑ p : InterfPair K, f p.1.1 p.1.2) =
      ∑ k : Fin K, ∑ l ∈ Finset.univ.erase k, f l k := by
  classical
  trans ∑ p ∈ Finset.univ.filter fun p : Fin K × Fin K ↦ p.1 ≠ p.2, f p.1 p.2
  · exact (Finset.sum_subtype (Finset.univ.filter fun p : Fin K × Fin K ↦ p.1 ≠ p.2)
      (fun p ↦ by simp) (fun p ↦ f p.1 p.2)).symm
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext l
  simp [Finset.mem_erase, Finset.mem_filter]

/-- `bdrisGram ch = A^H * A` where `A = stackedChannelMatrix ch`. -/
theorem bdrisGram_eq_conjTranspose_mul_self {K M : ℕ} {N_T N_R : Fin K → ℕ}
    (ch : BDRISChannel K M N_T N_R) :
    bdrisGram ch = (stackedChannelMatrix ch)ᴴ * stackedChannelMatrix ch := by
  ext q₁ q₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sigma,
    stackedChannelMatrix_apply, bdrisGram_def, Matrix.sum_apply, ← sum_interfPair_eq_sum_erase]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hblk := congrFun (congrFun
    (singlePair_kronecker_conjTranspose_mul_self (ch.F p.1.2) (ch.G p.1.1)) q₁) q₂
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using hblk.symm

/-- `bdrisGram ch` is positive semidefinite (Section III-B, line 304). -/
theorem bdrisGram_posSemidef {K M : ℕ} {N_T N_R : Fin K → ℕ} (ch : BDRISChannel K M N_T N_R) :
    (bdrisGram ch).PosSemidef := by
  rw [bdrisGram_eq_conjTranspose_mul_self]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- `bdrisGram ch` is Hermitian (`Σᴴ = Σ`). -/
theorem bdrisGram_isHermitian {K M : ℕ} {N_T N_R : Fin K → ℕ} (ch : BDRISChannel K M N_T N_R) :
    (bdrisGram ch).IsHermitian :=
  (bdrisGram_posSemidef ch).isHermitian

/-- Stacked direct-link vector `h` with block `(l, k)` equal to `vec(H_{lk})`. -/
def stackedDirectVec {K M : ℕ} {N_T N_R : Fin K → ℕ} (ch : BDRISChannel K M N_T N_R) :
    StackedRowIdx N_T N_R → ℂ :=
  fun ⟨p, r⟩ ↦ vecMat (ch.H p.1.1 p.1.2) r

theorem stackedDirectVec_apply {K M : ℕ} {N_T N_R : Fin K → ℕ}
    (ch : BDRISChannel K M N_T N_R) (p : InterfPair K)
    (r : Fin (N_T p.1.1) × Fin (N_R p.1.2)) :
    stackedDirectVec ch ⟨p, r⟩ = vecMat (ch.H p.1.1 p.1.2) r := by
  unfold stackedDirectVec; rfl

/-- `bdrisLinVec ch = A^H *ᵥ h` where `A = stackedChannelMatrix ch` and `h = stackedDirectVec ch`,
so `s ∈ range(Σ)` immediately from `range(A^H A) = range(A^H)`. -/
theorem bdrisLinVec_eq_conjTranspose_mulVec {K M : ℕ} {N_T N_R : Fin K → ℕ}
    (ch : BDRISChannel K M N_T N_R) :
    bdrisLinVec ch = (stackedChannelMatrix ch)ᴴ *ᵥ stackedDirectVec ch := by
  ext ⟨q₁, q₂⟩
  simp only [bdrisLinVec_def, vecMat_apply, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct, Fintype.sum_sigma,
    stackedChannelMatrix_apply, stackedDirectVec_apply, ← sum_interfPair_eq_sum_erase]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hvec := congrFun
    (vecMat_mul_mul_conjTranspose (ch.F p.1.2)ᴴ (ch.H p.1.1 p.1.2) (ch.G p.1.1)ᴴ) (q₁, q₂)
  rw [Matrix.conjTranspose_conjTranspose] at hvec
  simpa [vecMat_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct,
    Matrix.kroneckerMap_apply, Matrix.map_apply, RCLike.star_def] using hvec

/-- Equation (5): vectorized quadratic reformulation
`IL(Θ) = Re tr(T) + Re(r^H Σ r) + 2 Re(r^H s)` where `r = vec(Θ)`. -/
theorem ilCost_eq_quadratic {K M : ℕ} {N_T N_R : Fin K → ℕ}
    (ch : BDRISChannel K M N_T N_R) (Θ : Matrix (Fin M) (Fin M) ℂ) :
    ch.ilCost Θ =
      directIlConst ch +
        Complex.re (star (vecMat Θ) ⬝ᵥ (bdrisGram ch *ᵥ vecMat Θ)) +
        2 * Complex.re (star (vecMat Θ) ⬝ᵥ bdrisLinVec ch) := by
  let A := stackedChannelMatrix ch
  let r := vecMat Θ
  let h := stackedDirectVec ch
  have hAr : ∀ p : InterfPair K, ∀ idx : Fin (N_T p.1.1) × Fin (N_R p.1.2),
      (A *ᵥ r) ⟨p, idx⟩ = vecMat (ch.F p.1.2 * Θ * (ch.G p.1.1)ᴴ) idx := by
    intro p idx
    have hvec := congrFun
      (vecMat_mul_mul_conjTranspose (ch.F p.1.2) Θ (ch.G p.1.1)) idx
    simp only [A, r, Matrix.mulVec, dotProduct, stackedChannelMatrix_apply]
    simp only [Matrix.mulVec, dotProduct] at hvec
    exact hvec.symm
  have hquad :
      Complex.re (star r ⬝ᵥ (bdrisGram ch *ᵥ r)) =
        ∑ k : Fin K, ∑ l ∈ Finset.univ.erase k,
          sqFrobeniusNorm (ch.F k * Θ * (ch.G l)ᴴ) := by
    rw [bdrisGram_eq_conjTranspose_mul_self, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_conjTranspose]
    have hdot :
        star (A *ᵥ r) ⬝ᵥ (A *ᵥ r) =
          ∑ p : InterfPair K, ∑ idx : Fin (N_T p.1.1) × Fin (N_R p.1.2),
            star ((A *ᵥ r) ⟨p, idx⟩) * (A *ᵥ r) ⟨p, idx⟩ := by
      simp [dotProduct, Fintype.sum_sigma]
    rw [star_star]
    change Complex.re (star (A *ᵥ r) ⬝ᵥ (A *ᵥ r)) = _
    rw [hdot, Complex.re_sum, ← sum_interfPair_eq_sum_erase]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [sqFrobeniusNorm_eq_vecMat_normSq, Complex.re_sum]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [hAr p idx, RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_re]
  have hlin :
      Complex.re (star r ⬝ᵥ bdrisLinVec ch) =
        ∑ k : Fin K, ∑ l ∈ Finset.univ.erase k,
          Complex.re ((ch.H l k)ᴴ * (ch.F k * Θ * (ch.G l)ᴴ)).trace := by
    rw [bdrisLinVec_eq_conjTranspose_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_conjTranspose]
    have hconj :
        Complex.re (star (A *ᵥ r) ⬝ᵥ h) =
          Complex.re (star h ⬝ᵥ (A *ᵥ r)) := by
      have hst : star (star (A *ᵥ r) ⬝ᵥ h) = star h ⬝ᵥ (A *ᵥ r) := by
        simp [dotProduct, mul_comm]
      rw [← Complex.conj_re]
      exact congrArg Complex.re hst
    rw [star_star]
    change Complex.re (star (A *ᵥ r) ⬝ᵥ h) = _
    rw [hconj]
    have hdot2 :
        star h ⬝ᵥ (A *ᵥ r) =
          ∑ p : InterfPair K, ∑ idx : Fin (N_T p.1.1) × Fin (N_R p.1.2),
            star (h ⟨p, idx⟩) * (A *ᵥ r) ⟨p, idx⟩ := by
      simp [dotProduct, Fintype.sum_sigma]
    rw [hdot2, Complex.re_sum, ← sum_interfPair_eq_sum_erase]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    congr 1
    simp only [h, stackedDirectVec_apply, hAr p, vecMat_apply, Fintype.sum_prod_type, Matrix.trace,
      Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def]
  rw [hquad, hlin]
  simp only [BDRISChannel.ilCost_def, directIlConst_def, BDRISChannel.effChannel_def,
    sqFrobeniusNorm_add, Finset.sum_add_distrib, Finset.mul_sum]

/-! ### 3. Stacked Channel Operator, Range Inclusion, Rank Bound & Lemma 1 -/

/-- Stacked cross-channel linear operator sending a BD-RIS scattering matrix `Θ` to the tuple
`fun ⟨(l, k), _⟩ ↦ F_k * Θ * G_l^H` over all interfering pairs `(l, k)` with `l ≠ k`. -/
def stackedChannelOp {K M : ℕ} {N_T N_R : Fin K → ℕ} (ch : BDRISChannel K M N_T N_R) :
    Matrix (Fin M) (Fin M) ℂ →ₗ[ℂ]
      ((p : InterfPair K) → Matrix (Fin (N_R p.1.2)) (Fin (N_T p.1.1)) ℂ) where
  toFun Θ p := ch.F p.1.2 * Θ * (ch.G p.1.1)ᴴ
  map_add' Θ₁ Θ₂ := by
    ext p i j
    simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c Θ := by
    ext p i j
    simp [Matrix.mul_smul, Matrix.smul_mul]

@[simp]
theorem stackedChannelOp_apply {K M : ℕ} {N_T N_R : Fin K → ℕ}
    (ch : BDRISChannel K M N_T N_R) (Θ : Matrix (Fin M) (Fin M) ℂ) (p : InterfPair K) :
    stackedChannelOp ch Θ p = ch.F p.1.2 * Θ * (ch.G p.1.1)ᴴ := by
  unfold stackedChannelOp; rfl

/-- Target tuple `-fun ⟨(l, k), _⟩ ↦ H_{lk}` of negated direct interference channels. -/
def negDirectLinks {K M : ℕ} {N_T N_R : Fin K → ℕ} (ch : BDRISChannel K M N_T N_R) :
    (p : InterfPair K) → Matrix (Fin (N_R p.1.2)) (Fin (N_T p.1.1)) ℂ :=
  fun p ↦ -ch.H p.1.1 p.1.2

theorem negDirectLinks_apply {K M : ℕ} {N_T N_R : Fin K → ℕ}
    (ch : BDRISChannel K M N_T N_R) (p : InterfPair K) :
    negDirectLinks ch p = -ch.H p.1.1 p.1.2 := by
  unfold negDirectLinks; rfl

/-- Exact interference neutralization `IL(Θ) = 0` holds iff `stackedChannelOp ch Θ` equals the
negated direct links `-H_{lk}`. -/
theorem ilCost_eq_zero_iff_stackedChannelOp {K M : ℕ} {N_T N_R : Fin K → ℕ}
    (ch : BDRISChannel K M N_T N_R) (Θ : Matrix (Fin M) (Fin M) ℂ) :
    ch.ilCost Θ = 0 ↔ stackedChannelOp ch Θ = negDirectLinks ch := by
  rw [BDRISChannel.ilCost_eq_zero_iff]
  constructor
  · intro h
    ext p i j
    have hp := h p.1.2 p.1.1 p.2
    rw [BDRISChannel.effChannel_def, add_eq_zero_iff_eq_neg, eq_comm, neg_eq_iff_eq_neg] at hp
    have hij := congrFun (congrFun hp i) j
    simpa [stackedChannelOp_apply, negDirectLinks_apply] using hij
  · intro h k l hlk
    have hp := congrFun h ⟨(l, k), hlk⟩
    simp only [stackedChannelOp_apply, negDirectLinks_apply] at hp
    rw [BDRISChannel.effChannel_def, hp, add_neg_cancel]

/-- Vectorized linear equivalence between the stacked cross-link matrix tuple and
`StackedRowIdx N_T N_R → ℂ`. -/
def stackedTargetEquiv {K : ℕ} (N_T N_R : Fin K → ℕ) :
    ((p : InterfPair K) → Matrix (Fin (N_R p.1.2)) (Fin (N_T p.1.1)) ℂ) ≃ₗ[ℂ]
      (StackedRowIdx N_T N_R → ℂ) where
  toFun f idx := vecMat (f idx.1) idx.2
  invFun v p := unvecMat (fun r ↦ v ⟨p, r⟩)
  left_inv f := by
    ext p i j
    simp
  right_inv v := by
    ext ⟨p, ⟨j, i⟩⟩
    simp
  map_add' f g := by
    ext ⟨p, ⟨j, i⟩⟩
    simp
  map_smul' c f := by
    ext ⟨p, ⟨j, i⟩⟩
    simp

@[simp]
theorem stackedTargetEquiv_apply {K : ℕ} (N_T N_R : Fin K → ℕ)
    (f : (p : InterfPair K) → Matrix (Fin (N_R p.1.2)) (Fin (N_T p.1.1)) ℂ)
    (idx : StackedRowIdx N_T N_R) :
    stackedTargetEquiv N_T N_R f idx = vecMat (f idx.1) idx.2 := by
  unfold stackedTargetEquiv; rfl

/-- `stackedChannelMatrix ch` represents `stackedChannelOp ch` in vectorized coordinates. -/
theorem mulVecLin_stackedChannelMatrix_eq {K M : ℕ} {N_T N_R : Fin K → ℕ}
    (ch : BDRISChannel K M N_T N_R) :
    (stackedChannelMatrix ch).mulVecLin =
      (stackedTargetEquiv N_T N_R : _ →ₗ[ℂ] _).comp
        ((stackedChannelOp ch).comp (vecMatLinearEquiv M M).symm.toLinearMap) := by
  refine LinearMap.ext fun Θ ↦ funext fun ⟨p, r⟩ ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Matrix.mulVecLin_apply,
    vecMatLinearEquiv_symm_apply, stackedTargetEquiv_apply, stackedChannelOp_apply]
  have hvec := congrFun
    (vecMat_mul_mul_conjTranspose (ch.F p.1.2) (unvecMat Θ) (ch.G p.1.1)) r
  simp only [Matrix.mulVec, dotProduct, vecMat_unvecMat] at hvec
  rw [hvec]
  simp only [Matrix.mulVec, dotProduct, stackedChannelMatrix_apply]

/-- Range identity `range (A^H * A) = range (A^H)` for any complex matrix `A`. -/
private lemma range_conjTranspose_mul_self_eq_range_conjTranspose {m n : Type*}
    [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    LinearMap.range (Aᴴ * A).mulVecLin = LinearMap.range Aᴴ.mulVecLin := by
  classical
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rw [Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  · change (Aᴴ * A).rank = Aᴴ.rank
    rw [Matrix.rank_conjTranspose_mul_self, Matrix.rank_conjTranspose]

/-- Consistency property from Lemma 1 proof (line 304): `s ∈ colspan(Σ)`, i.e.
`bdrisLinVec ch ∈ LinearMap.range (bdrisGram ch).mulVecLin`. -/
theorem bdrisLinVec_mem_range {K M : ℕ} {N_T N_R : Fin K → ℕ}
    (ch : BDRISChannel K M N_T N_R) :
    bdrisLinVec ch ∈ LinearMap.range (bdrisGram ch).mulVecLin := by
  rw [bdrisGram_eq_conjTranspose_mul_self, bdrisLinVec_eq_conjTranspose_mulVec,
    range_conjTranspose_mul_self_eq_range_conjTranspose]
  exact LinearMap.mem_range_self _ _

/-- Total interfering link dimension `∑_{k} ∑_{l ≠ k} N_{R_k} * N_{T_l}`. -/
def totalInterfDim {K : ℕ} (N_T N_R : Fin K → ℕ) : ℕ :=
  ∑ k : Fin K, ∑ l ∈ Finset.univ.erase k, N_R k * N_T l

theorem totalInterfDim_def {K : ℕ} (N_T N_R : Fin K → ℕ) :
    totalInterfDim N_T N_R = ∑ k : Fin K, ∑ l ∈ Finset.univ.erase k, N_R k * N_T l := by
  unfold totalInterfDim; rfl

theorem card_stackedRowIdx {K : ℕ} (N_T N_R : Fin K → ℕ) :
    Fintype.card (StackedRowIdx N_T N_R) = totalInterfDim N_T N_R := by
  simp only [StackedRowIdx, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin,
    totalInterfDim_def, ← sum_interfPair_eq_sum_erase]
  refine Finset.sum_congr rfl fun p _ ↦ mul_comm _ _

/-- Rank bound (Section III-B, line 304):
`rank(Σ) ≤ min(M^2, ∑_{k} ∑_{l ≠ k} N_{R_k} N_{T_l})`. -/
theorem rank_bdrisGram_le {K M : ℕ} {N_T N_R : Fin K → ℕ}
    (ch : BDRISChannel K M N_T N_R) :
    (bdrisGram ch).rank ≤ min (M ^ 2) (totalInterfDim N_T N_R) := by
  rw [bdrisGram_eq_conjTranspose_mul_self, Matrix.rank_conjTranspose_mul_self]
  refine le_min ?_ ?_
  · exact (Matrix.rank_le_card_width _).trans_eq (by simp [sq])
  · exact (Matrix.rank_le_card_height _).trans_eq (card_stackedRowIdx N_T N_R)

/-- Surjectivity of `stackedChannelOp ch` is equivalent to `stackedChannelMatrix ch` having
full row rank, which is equivalent to `rank(bdrisGram ch) = ∑_{l ≠ k} N_{R_k} N_{T_l}`. -/
theorem surjective_stackedChannelOp_iff_rank_bdrisGram {K M : ℕ} {N_T N_R : Fin K → ℕ}
    (ch : BDRISChannel K M N_T N_R) :
    Function.Surjective (stackedChannelOp ch) ↔
      (bdrisGram ch).rank = totalInterfDim N_T N_R := by
  have hsurj :
      Function.Surjective (stackedChannelOp ch) ↔
        Function.Surjective (stackedChannelMatrix ch).mulVec := by
    rw [← Matrix.coe_mulVecLin, mulVecLin_stackedChannelMatrix_eq]
    constructor
    · intro h y
      obtain ⟨Θ, hΘ⟩ := h ((stackedTargetEquiv N_T N_R).symm y)
      refine ⟨vecMat Θ, ?_⟩
      simp [hΘ]
    · intro h z
      obtain ⟨v, hv⟩ := h (stackedTargetEquiv N_T N_R z)
      refine ⟨unvecMat v, ?_⟩
      apply (stackedTargetEquiv N_T N_R).injective
      simpa using hv
  rw [hsurj, Matrix.mulVec_surjective_iff_rank_eq_card, card_stackedRowIdx,
    bdrisGram_eq_conjTranspose_mul_self, Matrix.rank_conjTranspose_mul_self]

/-- **Lemma 1 (`\label{Prop:LemmaUnc}`, surjectivity form)**: if the stacked channel operator
`Θ ↦ (F_k Θ G_l^H)_{l ≠ k}` is surjective (which forces `∑_{l ≠ k} N_{R_k} N_{T_l} ≤ M^2`),
then an unconstrained BD-RIS matrix `Θ` can neutralize interference completely (`IL(Θ) = 0`)
for any direct-link family `H`. -/
theorem exists_unconstrained_bdris_zero_il_of_surjective {K M : ℕ} {N_T N_R : Fin K → ℕ}
    (ch : BDRISChannel K M N_T N_R)
    (hsurj : Function.Surjective (stackedChannelOp ch)) :
    totalInterfDim N_T N_R ≤ M ^ 2 ∧
      ∃ Θ : Matrix (Fin M) (Fin M) ℂ, ch.ilCost Θ = 0 := by
  have hrank : (bdrisGram ch).rank = totalInterfDim N_T N_R :=
    (surjective_stackedChannelOp_iff_rank_bdrisGram ch).mp hsurj
  have hle : totalInterfDim N_T N_R ≤ M ^ 2 := by
    rw [← hrank]
    exact (rank_bdrisGram_le ch).trans (min_le_left _ _)
  refine ⟨hle, ?_⟩
  obtain ⟨Θ, hΘ⟩ := hsurj (negDirectLinks ch)
  exact ⟨Θ, (ilCost_eq_zero_iff_stackedChannelOp ch Θ).mpr hΘ⟩

/-- **Lemma 1 (`\label{Prop:LemmaUnc}`, full-rank Gram form)**: when `bdrisGram ch` has full row
rank `∑_{k} ∑_{l ≠ k} N_{R_k} N_{T_l}` (forcing `∑_{k} ∑_{l ≠ k} N_{R_k} N_{T_l} ≤ M^2`),
there exists an unconstrained BD-RIS `Θ` achieving `IL(Θ) = 0`. -/
theorem exists_unconstrained_bdris_zero_il_of_rank_eq {K M : ℕ} {N_T N_R : Fin K → ℕ}
    (ch : BDRISChannel K M N_T N_R)
    (hrank : (bdrisGram ch).rank = totalInterfDim N_T N_R) :
    totalInterfDim N_T N_R ≤ M ^ 2 ∧
      ∃ Θ : Matrix (Fin M) (Fin M) ℂ, ch.ilCost Θ = 0 :=
  exists_unconstrained_bdris_zero_il_of_surjective ch
    ((surjective_stackedChannelOp_iff_rank_bdrisGram ch).mpr hrank)

/-! ### 4. Symmetric Unconstrained BD-RIS & Remark 1 Corollaries -/

/-- The `ℂ`-subspace of `M × M` complex symmetric matrices `{Θ | Θᵀ = Θ}`. -/
def symmMatrixSubmodule (M : ℕ) : Submodule ℂ (Matrix (Fin M) (Fin M) ℂ) where
  carrier := {Θ | Θ.IsSymm}
  add_mem' hA hB := hA.add hB
  zero_mem' := Matrix.isSymm_zero
  smul_mem' c _ hA := hA.smul c

@[simp]
theorem mem_symmMatrixSubmodule {M : ℕ} (Θ : Matrix (Fin M) (Fin M) ℂ) :
    Θ ∈ symmMatrixSubmodule M ↔ Θ.IsSymm :=
  Iff.rfl

private abbrev SymmUpperIdx (M : ℕ) :=
  {p : Fin M × Fin M // p.1 ≤ p.2}

private lemma card_symmUpperIdx (M : ℕ) :
    Fintype.card (SymmUpperIdx M) = M * (M + 1) / 2 := by
  rw [Fintype.card_subtype]
  have hcard :
      (Finset.univ.filter fun p : Fin M × Fin M ↦ p.1 ≤ p.2).card =
        ∑ j : Fin M, (Finset.Iic j).card := by
    have hbij :
        (Finset.univ.filter fun p : Fin M × Fin M ↦ p.1 ≤ p.2) =
          (Finset.univ.sigma fun j : Fin M ↦ Finset.Iic j).map
            ⟨fun x ↦ (x.2, x.1), fun x y h ↦ by cases x; cases y; simp_all⟩ := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_sigma,
        Finset.mem_Iic, Sigma.exists]
      exact ⟨fun h ↦ ⟨j, i, h, rfl⟩, fun ⟨_, _, hba, h⟩ ↦ by cases h; exact hba⟩
    rw [hbij, Finset.card_map, Finset.card_sigma]
  rw [hcard]
  simp only [Fin.card_Iic, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one]
  have hsum : ∑ x : Fin M, (x : ℕ) = M * (M - 1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ i), Finset.sum_range_id]
  rw [hsum]
  cases M with
  | zero => simp
  | succ n =>
    simp only [Nat.add_sub_cancel]
    have h2 : 2 ∣ (n + 1) * n := by
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨(2 * k + 1) * k, by ring⟩
      · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
    obtain ⟨m, hm⟩ := h2
    have hm2 : (n + 1) * (n + 1 + 1) = 2 * (m + (n + 1)) := by linarith
    rw [hm, hm2, Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by omega)]

private def symmUpperLinearEquiv (M : ℕ) :
    (SymmUpperIdx M → ℂ) ≃ₗ[ℂ] symmMatrixSubmodule M where
  toFun v :=
    ⟨Matrix.of fun i j ↦ if h : i ≤ j then v ⟨(i, j), h⟩ else v ⟨(j, i), le_of_not_ge h⟩, by
      ext i j
      rw [Matrix.transpose_apply, Matrix.of_apply, Matrix.of_apply]
      by_cases hij : i ≤ j
      · by_cases hji : j ≤ i
        · have heq : i = j := le_antisymm hij hji
          subst heq
          simp
        · simp [hij, hji]
      · have hji : j ≤ i := le_of_not_ge hij
        simp [hij, hji]⟩
  invFun Θ q := Θ.1 q.1.1 q.1.2
  left_inv v := by
    ext ⟨⟨i, j⟩, h⟩
    simp [h]
  right_inv Θ := by
    ext i j
    dsimp only
    rw [Matrix.of_apply]
    by_cases hij : i ≤ j
    · simp [hij]
    · simp [hij, Θ.2.apply j i]
  map_add' x y := by
    ext i j
    simp only [Submodule.coe_add, Matrix.add_apply, Matrix.of_apply, Pi.add_apply]
    by_cases hij : i ≤ j <;> simp [hij]
  map_smul' c x := by
    ext i j
    simp only [SetLike.val_smul, Matrix.smul_apply, Matrix.of_apply, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply]
    by_cases hij : i ≤ j <;> simp [hij]

/-- The `ℂ`-dimension of the space of symmetric `M × M` matrices is `M * (M + 1) / 2`
(Section III-B, line 304). -/
theorem finrank_symmMatrixSubmodule (M : ℕ) :
    Module.finrank ℂ (symmMatrixSubmodule M) = M * (M + 1) / 2 := by
  rw [← (symmUpperLinearEquiv M).finrank_eq, Module.finrank_pi, card_symmUpperIdx]

/-- Restriction of `stackedChannelOp ch` to symmetric `M × M` BD-RIS matrices `Θᵀ = Θ`. -/
def symmStackedChannelOp {K M : ℕ} {N_T N_R : Fin K → ℕ} (ch : BDRISChannel K M N_T N_R) :
    symmMatrixSubmodule M →ₗ[ℂ]
      ((p : InterfPair K) → Matrix (Fin (N_R p.1.2)) (Fin (N_T p.1.1)) ℂ) :=
  (stackedChannelOp ch).comp (symmMatrixSubmodule M).subtype

theorem finrank_interfTarget {K : ℕ} (N_T N_R : Fin K → ℕ) :
    Module.finrank ℂ ((p : InterfPair K) → Matrix (Fin (N_R p.1.2)) (Fin (N_T p.1.1)) ℂ) =
      totalInterfDim N_T N_R := by
  have heqv :
      ((p : InterfPair K) → Matrix (Fin (N_R p.1.2)) (Fin (N_T p.1.1)) ℂ) ≃ₗ[ℂ]
        (StackedRowIdx N_T N_R → ℂ) :=
    stackedTargetEquiv N_T N_R
  rw [heqv.finrank_eq, Module.finrank_pi, card_stackedRowIdx]

/-- **Symmetric unconstrained BD-RIS corollary (Section III-B, line 304)**:
if `symmStackedChannelOp ch` is surjective, then `∑_{l ≠ k} N_{R_k} N_{T_l} ≤ M(M+1)/2` and
there exists a symmetric unconstrained BD-RIS `Θ` (`Θᵀ = Θ`) achieving `IL(Θ) = 0`. -/
theorem exists_symm_unconstrained_bdris_zero_il_of_surjective {K M : ℕ} {N_T N_R : Fin K → ℕ}
    (ch : BDRISChannel K M N_T N_R)
    (hsurj : Function.Surjective (symmStackedChannelOp ch)) :
    totalInterfDim N_T N_R ≤ M * (M + 1) / 2 ∧
      ∃ Θ : Matrix (Fin M) (Fin M) ℂ, Θ.IsSymm ∧ ch.ilCost Θ = 0 := by
  have hle : totalInterfDim N_T N_R ≤ M * (M + 1) / 2 := by
    rw [← finrank_interfTarget N_T N_R, ← finrank_symmMatrixSubmodule M]
    have htop : LinearMap.range (symmStackedChannelOp ch) = ⊤ :=
      LinearMap.range_eq_top.mpr hsurj
    rw [← finrank_top (R := ℂ)
      (M := (p : InterfPair K) → Matrix (Fin (N_R p.1.2)) (Fin (N_T p.1.1)) ℂ), ← htop]
    exact LinearMap.finrank_range_le _
  refine ⟨hle, ?_⟩
  obtain ⟨⟨Θ, hsymm⟩, hΘ⟩ := hsurj (negDirectLinks ch)
  exact ⟨Θ, hsymm, (ilCost_eq_zero_iff_stackedChannelOp ch Θ).mpr hΘ⟩

/-- **Remark 1 (equal-antenna formula)**: when `N_T l = nT` and `N_R k = nR` for all users,
`totalInterfDim (fun _ ↦ nT) (fun _ ↦ nR) = K * (K - 1) * nR * nT`. -/
theorem totalInterfDim_const (K nT nR : ℕ) :
    totalInterfDim (fun _ : Fin K ↦ nT) (fun _ : Fin K ↦ nR) = K * (K - 1) * nR * nT := by
  simp only [totalInterfDim_def, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- **Remark 1 (equal-antenna specialization)**: surjectivity in the homogeneous `N_R × N_T`
setting forces `K * (K - 1) * N_R * N_T ≤ M^2` and yields `Θ` with `IL(Θ) = 0`. -/
theorem exists_unconstrained_bdris_zero_il_const_antennas {K M nT nR : ℕ}
    (ch : BDRISChannel K M (fun _ ↦ nT) (fun _ ↦ nR))
    (hsurj : Function.Surjective (stackedChannelOp ch)) :
    K * (K - 1) * nR * nT ≤ M ^ 2 ∧
      ∃ Θ : Matrix (Fin M) (Fin M) ℂ, ch.ilCost Θ = 0 := by
  simpa [totalInterfDim_const] using exists_unconstrained_bdris_zero_il_of_surjective ch hsurj

/-- **Remark 1 (post-precoding/decoding specialization)**: when precoders `V` and decoders `U`
are absorbed via `ch.projectedChannel U V`, surjectivity of the projected stacked channel
operator forces `∑_{k} ∑_{l ≠ k} d_k d_l ≤ M^2` and yields `Θ` with `precodedIlCost U V Θ = 0`. -/
theorem exists_unconstrained_bdris_zero_precoded_il_of_surjective {K M : ℕ}
    {N_T N_R d : Fin K → ℕ} (ch : BDRISChannel K M N_T N_R)
    (U : ∀ k : Fin K, Matrix (Fin (N_R k)) (Fin (d k)) ℂ)
    (V : ∀ l : Fin K, Matrix (Fin (N_T l)) (Fin (d l)) ℂ)
    (hsurj : Function.Surjective (stackedChannelOp (ch.projectedChannel U V))) :
    totalInterfDim d d ≤ M ^ 2 ∧
      ∃ Θ : Matrix (Fin M) (Fin M) ℂ, ch.precodedIlCost U V Θ = 0 := by
  obtain ⟨hle, Θ, hΘ⟩ :=
    exists_unconstrained_bdris_zero_il_of_surjective (ch.projectedChannel U V) hsurj
  exact ⟨hle, Θ, by rwa [BDRISChannel.precodedIlCost_eq_projected_ilCost]⟩

/-! ### 5. Exactness vs. Rank Deficiency in Lemma 1 (`Prop:LemmaUnc`) & Section V-A -/

/-- Counterexample to Lemma 1 (`\label{Prop:LemmaUnc}`, line 292), its proof (`line 304`),
and the Section V-A rank-54 claim (`line 662`) for `K = 3`, `N_T = N_R = 3`, `M = 8`:
even though `M = 8 ≥ 3 = max(N_T, N_R)` and `M^2 = 64 ≥ 54 = ∑_{l ≠ k} N_{R_k} N_{T_l}`,
for EVERY choice of channels `F : Fin 3 → Matrix (Fin 3) (Fin 8) ℂ` and
`G : Fin 3 → Matrix (Fin 3) (Fin 8) ℂ`, `stackedChannelOp ch` is NEVER surjective (and hence
`(bdrisGram ch).rank < 54` and there exists `H` for which no `Θ` achieves `IL(Θ) = 0`).
In fact, since `∑_k N_{R_k} = 9 > 8 = M` and `∑_l N_{T_l} = 9 > 8 = M`, any linear dependencies
`∑_k F_k^T a_k = 0` and `∑_l G_l^H b_l = 0` produce a nonzero tuple `(Y_{lk})_{l ≠ k}` satisfying
`∑_{l ≠ k} G_l^H * Y_{lk} * F_k = 0`. -/
theorem not_surjective_stackedChannelOp_three_user_eight_elem
    (F : Fin 3 → Matrix (Fin 3) (Fin 8) ℂ)
    (G : Fin 3 → Matrix (Fin 3) (Fin 8) ℂ) :
    ¬ Function.Surjective
      (stackedChannelOp (BDRISChannel.mk (fun _ _ ↦ 0) G F)) := by
  intro hsurj
  let Fmap : (Fin 3 → (Fin 3 → ℂ)) →ₗ[ℂ] (Fin 8 → ℂ) :=
    { toFun := fun a ↦ ∑ k : Fin 3, (F k)ᵀ *ᵥ a k
      map_add' := fun a b ↦ by
        simp only [Pi.add_apply, Matrix.mulVec_add, Finset.sum_add_distrib]
      map_smul' := fun c a ↦ by
        simp only [Pi.smul_apply, Matrix.mulVec_smul, Finset.smul_sum, RingHom.id_apply] }
  let Gmap : (Fin 3 → (Fin 3 → ℂ)) →ₗ[ℂ] (Fin 8 → ℂ) :=
    { toFun := fun b ↦ ∑ l : Fin 3, (G l)ᴴ *ᵥ b l
      map_add' := fun a b ↦ by
        simp only [Pi.add_apply, Matrix.mulVec_add, Finset.sum_add_distrib]
      map_smul' := fun c a ↦ by
        simp only [Pi.smul_apply, Matrix.mulVec_smul, Finset.smul_sum, RingHom.id_apply] }
  have hFdim : Module.finrank ℂ (Fin 8 → ℂ) < Module.finrank ℂ (Fin 3 → (Fin 3 → ℂ)) := by
    simp [Module.finrank_pi_fintype]
  have hGdim : Module.finrank ℂ (Fin 8 → ℂ) < Module.finrank ℂ (Fin 3 → (Fin 3 → ℂ)) := by
    simp [Module.finrank_pi_fintype]
  have hF_not_inj : ¬ Function.Injective Fmap := fun hinj ↦
    not_lt_of_ge (LinearMap.finrank_le_finrank_of_injective hinj) hFdim
  have hG_not_inj : ¬ Function.Injective Gmap := fun hinj ↦
    not_lt_of_ge (LinearMap.finrank_le_finrank_of_injective hinj) hGdim
  obtain ⟨a, ha0, ha_ker⟩ : ∃ a ≠ 0, Fmap a = 0 := by
    by_contra h
    push Not at h
    refine hF_not_inj (LinearMap.ker_eq_bot.mp ((Submodule.eq_bot_iff _).mpr ?_))
    intro x hx
    by_contra hx0
    exact h x hx0 hx
  obtain ⟨b, hb0, hb_ker⟩ : ∃ b ≠ 0, Gmap b = 0 := by
    by_contra h
    push Not at h
    refine hG_not_inj (LinearMap.ker_eq_bot.mp ((Submodule.eq_bot_iff _).mpr ?_))
    intro x hx
    by_contra hx0
    exact h x hx0 hx
  have ha_sum : ∑ k : Fin 3, (F k)ᵀ *ᵥ a k = 0 := ha_ker
  have hb_sum : ∑ l : Fin 3, (G l)ᴴ *ᵥ b l = 0 := hb_ker
  have key_trace : ∀ (Y : ∀ l k : Fin 3, Matrix (Fin 3) (Fin 3) ℂ),
      (∑ k : Fin 3, ∑ l ∈ Finset.univ.erase k, (G l)ᴴ * Y l k * F k = 0) →
      (∃ l k : Fin 3, l ≠ k ∧ Y l k ≠ 0) → False := by
    intro Y hsum ⟨l₀, k₀, hne0, hY0⟩
    let ch : BDRISChannel 3 8 (fun _ ↦ 3) (fun _ ↦ 3) :=
      { H := fun l k ↦ -(Y l k)ᴴ
        G := G
        F := F }
    have hsurj_ch : Function.Surjective (stackedChannelOp ch) := by
      intro y
      obtain ⟨Θ, hΘ⟩ := hsurj y
      exact ⟨Θ, hΘ⟩
    obtain ⟨Θ, hΘ⟩ := hsurj_ch (negDirectLinks ch)
    have hmatch : ∀ k l : Fin 3, l ≠ k → F k * Θ * (G l)ᴴ = (Y l k)ᴴ := by
      intro k l hlk
      have hp := congrFun hΘ ⟨(l, k), hlk⟩
      simpa [stackedChannelOp_apply, negDirectLinks_apply, ch] using hp
    have hpos : 0 < ∑ k : Fin 3, ∑ l ∈ Finset.univ.erase k, sqFrobeniusNorm (Y l k)ᴴ := by
      refine Finset.sum_pos' (fun k _ ↦
        Finset.sum_nonneg fun l _ ↦ sqFrobeniusNorm_nonneg _) ?_
      refine ⟨k₀, Finset.mem_univ k₀, Finset.sum_pos' (fun l _ ↦ sqFrobeniusNorm_nonneg _) ?_⟩
      refine ⟨l₀, Finset.mem_erase.mpr ⟨hne0, Finset.mem_univ l₀⟩, ?_⟩
      rw [sqFrobeniusNorm_conjTranspose]
      exact lt_of_le_of_ne (sqFrobeniusNorm_nonneg _)
        (Ne.symm ((sqFrobeniusNorm_eq_zero_iff _).not.mpr hY0))
    have hzero :
        (∑ k : Fin 3, ∑ l ∈ Finset.univ.erase k, sqFrobeniusNorm (Y l k)ᴴ : ℝ) = 0 := by
      have htr :
          (∑ k : Fin 3, ∑ l ∈ Finset.univ.erase k, ((Y l k) * (Y l k)ᴴ).trace) = 0 := by
        calc
          ∑ k : Fin 3, ∑ l ∈ Finset.univ.erase k, ((Y l k) * (Y l k)ᴴ).trace
            = ∑ k : Fin 3, ∑ l ∈ Finset.univ.erase k,
                (Y l k * (F k * Θ * (G l)ᴴ)).trace := by
              refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l hl ↦ ?_
              rw [hmatch k l (Finset.ne_of_mem_erase hl)]
          _ = ∑ k : Fin 3, ∑ l ∈ Finset.univ.erase k,
                (Θ * ((G l)ᴴ * Y l k * F k)).trace := by
              refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
              have hassoc1 : Y l k * (F k * Θ * (G l)ᴴ) = (Y l k * F k * Θ) * (G l)ᴴ := by
                simp [Matrix.mul_assoc]
              have hassoc2 : (G l)ᴴ * (Y l k * F k * Θ) = ((G l)ᴴ * Y l k * F k) * Θ := by
                simp [Matrix.mul_assoc]
              rw [hassoc1, Matrix.trace_mul_comm, hassoc2, Matrix.trace_mul_comm]
          _ = (Θ * ∑ k : Fin 3, ∑ l ∈ Finset.univ.erase k, (G l)ᴴ * Y l k * F k).trace := by
              simp only [Matrix.mul_sum, Matrix.trace_sum]
          _ = 0 := by rw [hsum, Matrix.mul_zero, Matrix.trace_zero]
      have hre :
          (∑ k : Fin 3, ∑ l ∈ Finset.univ.erase k, sqFrobeniusNorm (Y l k)ᴴ) =
            Complex.re (∑ k : Fin 3, ∑ l ∈ Finset.univ.erase k, ((Y l k) * (Y l k)ᴴ).trace) := by
        simp only [sqFrobeniusNorm_def, Matrix.conjTranspose_conjTranspose, Complex.re_sum]
      rw [hre, htr, Complex.zero_re]
    linarith
  have outer_mul_right {m n : ℕ} (v : Fin m → ℂ) (w : Fin n → ℂ) (A : Matrix (Fin n) (Fin 8) ℂ) :
      Matrix.vecMulVec v w * A = Matrix.vecMulVec v (Aᵀ *ᵥ w) := by
    ext i j
    simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, mul_left_comm,
      mul_comm, Finset.mul_sum]
  have left_mul_outer {m n : ℕ} (B : Matrix (Fin 8) (Fin m) ℂ) (v : Fin m → ℂ) (w : Fin n → ℂ) :
      B * Matrix.vecMulVec v w = Matrix.vecMulVec (B *ᵥ v) w := by
    ext i j
    simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, mul_assoc,
      Finset.sum_mul]
  let e0 : Fin 3 → ℂ := Pi.single 0 1
  have hcase_a : ∀ (k₀ k₁ k₂ : Fin 3),
      k₀ ≠ k₁ → k₀ ≠ k₂ → k₁ ≠ k₂ → a k₀ = 0 → False := by
    intro k₀ k₁ k₂ h01 h02 h12 hak0
    have hne12 : a k₁ ≠ 0 ∨ a k₂ ≠ 0 := by
      by_contra hboth
      push Not at hboth
      apply ha0
      ext k i
      have hk : k = k₀ ∨ k = k₁ ∨ k = k₂ := by
        have hk0 := k₀.2; have hk1 := k₁.2; have hk2 := k₂.2; have hkk := k.2
        have h01' : k₀.1 ≠ k₁.1 := Fin.val_ne_of_ne h01
        have h02' : k₀.1 ≠ k₂.1 := Fin.val_ne_of_ne h02
        have h12' : k₁.1 ≠ k₂.1 := Fin.val_ne_of_ne h12
        simp only [Fin.ext_iff]; omega
      rcases hk with rfl | rfl | rfl <;> simp [hak0, hboth.1, hboth.2]
    let Y : ∀ l k : Fin 3, Matrix (Fin 3) (Fin 3) ℂ := fun l k ↦
      if l = k₀ ∧ k ≠ k₀ then Matrix.vecMulVec e0 (a k) else 0
    refine key_trace Y ?_ ?_
    · have huniv : ∀ k : Fin 3,
          ∑ l ∈ Finset.univ.erase k, (G l)ᴴ * Y l k * F k =
            if k = k₀ then 0 else (G k₀)ᴴ * Matrix.vecMulVec e0 (a k) * F k := by
        intro k
        by_cases hk : k = k₀
        · subst hk
          simp only [↓reduceIte]
          refine Finset.sum_eq_zero fun l hl ↦ ?_
          have hlk := Finset.ne_of_mem_erase hl
          simp [Y, hlk]
        · simp only [hk, ↓reduceIte]
          rw [Finset.sum_eq_single k₀]
          · simp [Y, hk]
          · intro l _ hl
            simp [Y, hl]
          · intro hmem
            exact absurd (Finset.mem_erase.mpr ⟨Ne.symm hk, Finset.mem_univ k₀⟩) hmem
      simp_rw [huniv]
      have hsplit :
          (∑ k : Fin 3, (if k = k₀ then 0 else (G k₀)ᴴ * Matrix.vecMulVec e0 (a k) * F k)) =
            ∑ k : Fin 3, (G k₀)ᴴ * Matrix.vecMulVec e0 (a k) * F k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk : k = k₀
        · subst hk; simp [hak0, Matrix.vecMulVec_zero]
        · simp [hk]
      rw [hsplit]
      have hfac :
          ∑ k : Fin 3, (G k₀)ᴴ * Matrix.vecMulVec e0 (a k) * F k =
            Matrix.vecMulVec ((G k₀)ᴴ *ᵥ e0) (∑ k : Fin 3, (F k)ᵀ *ᵥ a k) := by
        have hterm : ∀ k : Fin 3,
            (G k₀)ᴴ * Matrix.vecMulVec e0 (a k) * F k =
              Matrix.vecMulVec ((G k₀)ᴴ *ᵥ e0) ((F k)ᵀ *ᵥ a k) := fun k ↦ by
          rw [Matrix.mul_assoc, outer_mul_right, left_mul_outer]
        simp_rw [hterm]
        ext i j
        simp [Matrix.sum_apply, Matrix.vecMulVec_apply, Finset.mul_sum]
      rw [hfac, ha_sum, Matrix.vecMulVec_zero]
    · rcases hne12 with h1 | h2
      · refine ⟨k₀, k₁, h01, ?_⟩
        intro hzero
        obtain ⟨j, hj⟩ := Function.ne_iff.mp h1
        have h0 := congrFun (congrFun hzero 0) j
        simp only [Y, Ne.symm h01, ne_eq, not_false_eq_true, and_self, ↓reduceIte,
          Matrix.vecMulVec_apply, e0, Pi.single_eq_same, one_mul, Matrix.zero_apply] at h0
        exact hj h0
      · refine ⟨k₀, k₂, h02, ?_⟩
        intro hzero
        obtain ⟨j, hj⟩ := Function.ne_iff.mp h2
        have h0 := congrFun (congrFun hzero 0) j
        simp only [Y, Ne.symm h02, ne_eq, not_false_eq_true, and_self, ↓reduceIte,
          Matrix.vecMulVec_apply, e0, Pi.single_eq_same, one_mul, Matrix.zero_apply] at h0
        exact hj h0
  have hcase_b : ∀ (l₀ l₁ l₂ : Fin 3),
      l₀ ≠ l₁ → l₀ ≠ l₂ → l₁ ≠ l₂ → b l₀ = 0 → False := by
    intro l₀ l₁ l₂ h01 h02 h12 hbl0
    have hne12 : b l₁ ≠ 0 ∨ b l₂ ≠ 0 := by
      by_contra hboth
      push Not at hboth
      apply hb0
      ext l i
      have hl : l = l₀ ∨ l = l₁ ∨ l = l₂ := by
        have hl0 := l₀.2; have hl1 := l₁.2; have hl2 := l₂.2; have hll := l.2
        have h01' : l₀.1 ≠ l₁.1 := Fin.val_ne_of_ne h01
        have h02' : l₀.1 ≠ l₂.1 := Fin.val_ne_of_ne h02
        have h12' : l₁.1 ≠ l₂.1 := Fin.val_ne_of_ne h12
        simp only [Fin.ext_iff]; omega
      rcases hl with rfl | rfl | rfl <;> simp [hbl0, hboth.1, hboth.2]
    let Y : ∀ l k : Fin 3, Matrix (Fin 3) (Fin 3) ℂ := fun l k ↦
      if k = l₀ ∧ l ≠ l₀ then Matrix.vecMulVec (b l) e0 else 0
    refine key_trace Y ?_ ?_
    · rw [Finset.sum_eq_single l₀]
      · have hsplit :
            ∑ l ∈ Finset.univ.erase l₀, (G l)ᴴ * Y l l₀ * F l₀ =
              ∑ l : Fin 3, (G l)ᴴ * Matrix.vecMulVec (b l) e0 * F l₀ := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l₀), hbl0, Matrix.zero_vecMulVec,
            Matrix.mul_zero, Matrix.zero_mul, zero_add]
          refine Finset.sum_congr rfl fun l hl ↦ ?_
          simp [Y, Finset.ne_of_mem_erase hl]
        rw [hsplit]
        have hfac :
            ∑ l : Fin 3, (G l)ᴴ * Matrix.vecMulVec (b l) e0 * F l₀ =
              Matrix.vecMulVec (∑ l : Fin 3, (G l)ᴴ *ᵥ b l) ((F l₀)ᵀ *ᵥ e0) := by
          have hterm : ∀ l : Fin 3,
              (G l)ᴴ * Matrix.vecMulVec (b l) e0 * F l₀ =
                Matrix.vecMulVec ((G l)ᴴ *ᵥ b l) ((F l₀)ᵀ *ᵥ e0) := fun l ↦ by
            rw [Matrix.mul_assoc, outer_mul_right, left_mul_outer]
          simp_rw [hterm]
          ext i j
          simp [Matrix.sum_apply, Matrix.vecMulVec_apply, Finset.sum_mul]
        rw [hfac, hb_sum, Matrix.zero_vecMulVec]
      · intro k _ hk
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        simp [Y, hk]
      · intro hmem
        exact absurd (Finset.mem_univ l₀) hmem
    · rcases hne12 with h1 | h2
      · refine ⟨l₁, l₀, Ne.symm h01, ?_⟩
        intro hzero
        obtain ⟨i, hi⟩ := Function.ne_iff.mp h1
        have h0 := congrFun (congrFun hzero i) 0
        simp only [Y, Ne.symm h01, ne_eq, not_false_eq_true, and_self, ↓reduceIte,
          Matrix.vecMulVec_apply, e0, Pi.single_eq_same, mul_one, Matrix.zero_apply] at h0
        exact hi h0
      · refine ⟨l₂, l₀, Ne.symm h02, ?_⟩
        intro hzero
        obtain ⟨i, hi⟩ := Function.ne_iff.mp h2
        have h0 := congrFun (congrFun hzero i) 0
        simp only [Y, Ne.symm h02, ne_eq, not_false_eq_true, and_self, ↓reduceIte,
          Matrix.vecMulVec_apply, e0, Pi.single_eq_same, mul_one, Matrix.zero_apply] at h0
        exact hi h0
  have ha_all : ∀ k : Fin 3, a k ≠ 0 := by
    intro k hk
    fin_cases k
    · exact hcase_a 0 1 2 (by decide) (by decide) (by decide) hk
    · exact hcase_a 1 0 2 (by decide) (by decide) (by decide) hk
    · exact hcase_a 2 0 1 (by decide) (by decide) (by decide) hk
  have hb_all : ∀ l : Fin 3, b l ≠ 0 := by
    intro l hl
    fin_cases l
    · exact hcase_b 0 1 2 (by decide) (by decide) (by decide) hl
    · exact hcase_b 1 0 2 (by decide) (by decide) (by decide) hl
    · exact hcase_b 2 0 1 (by decide) (by decide) (by decide) hl
  let Y : ∀ l k : Fin 3, Matrix (Fin 3) (Fin 3) ℂ := fun l k ↦
    if k = 0 ∧ l ≠ 0 then Matrix.vecMulVec (b l) (a 0)
    else if l = 0 ∧ k ≠ 0 then -Matrix.vecMulVec (b 0) (a k)
    else 0
  refine key_trace Y ?_ ?_
  · have hcalc :
        ∑ k : Fin 3, ∑ l ∈ Finset.univ.erase k, (G l)ᴴ * Y l k * F k =
          (G 1)ᴴ * Matrix.vecMulVec (b 1) (a 0) * F 0 +
          (G 2)ᴴ * Matrix.vecMulVec (b 2) (a 0) * F 0 -
          (G 0)ᴴ * Matrix.vecMulVec (b 0) (a 1) * F 1 -
          (G 0)ᴴ * Matrix.vecMulVec (b 0) (a 2) * F 2 := by
      simp only [Fin.sum_univ_three, Finset.mem_univ, Finset.sum_erase_eq_sub]
      simp [Y]
      abel
    rw [hcalc]
    have hterm : ∀ l k : Fin 3,
        (G l)ᴴ * Matrix.vecMulVec (b l) (a k) * F k =
          Matrix.vecMulVec ((G l)ᴴ *ᵥ b l) ((F k)ᵀ *ᵥ a k) := fun l k ↦ by
      rw [Matrix.mul_assoc, outer_mul_right, left_mul_outer]
    simp_rw [hterm]
    have ha12 : (F 1)ᵀ *ᵥ a 1 + (F 2)ᵀ *ᵥ a 2 = -((F 0)ᵀ *ᵥ a 0) := by
      rw [Fin.sum_univ_three] at ha_sum
      exact eq_neg_of_add_eq_zero_right (by simpa [add_comm, add_left_comm, add_assoc] using ha_sum)
    have hb12 : (G 1)ᴴ *ᵥ b 1 + (G 2)ᴴ *ᵥ b 2 = -((G 0)ᴴ *ᵥ b 0) := by
      rw [Fin.sum_univ_three] at hb_sum
      exact eq_neg_of_add_eq_zero_right (by simpa [add_comm, add_left_comm, add_assoc] using hb_sum)
    ext i j
    have ha12j := congrFun ha12 j
    have hb12i := congrFun hb12 i
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.zero_apply,
      Pi.add_apply, Pi.neg_apply] at ha12j hb12i ⊢
    linear_combination ((F 0)ᵀ *ᵥ a 0) j * hb12i - ((G 0)ᴴ *ᵥ b 0) i * ha12j
  · refine ⟨1, 0, by decide, ?_⟩
    simp only [Y, Fin.isValue, one_ne_zero]
    intro hzero
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (hb_all 1)
    obtain ⟨j, hj⟩ := Function.ne_iff.mp (ha_all 0)
    have := congrFun (congrFun hzero i) j
    simp [Matrix.vecMulVec_apply] at this
    exact this.elim hi hj

/-- Corollary of `not_surjective_stackedChannelOp_three_user_eight_elem`:
for the `(3 × 3, 2)^3` MIMO-IC with `M = 8` from Section V-A (`line 662`), `bdrisGram` NEVER
reaches rank `54`, and for every `(F, G)` there exists a direct-link family `H` for which no
unconstrained BD-RIS `Θ : Matrix (Fin 8) (Fin 8) ℂ` achieves `IL(Θ) = 0`. -/
theorem rank_bdrisGram_lt_three_user_eight_elem
    (F : Fin 3 → Matrix (Fin 3) (Fin 8) ℂ)
    (G : Fin 3 → Matrix (Fin 3) (Fin 8) ℂ) :
    (bdrisGram (BDRISChannel.mk (fun _ _ ↦ 0) G F)).rank < 54 ∧
      ∃ H : Fin 3 → Fin 3 → Matrix (Fin 3) (Fin 3) ℂ,
        ∀ Θ : Matrix (Fin 8) (Fin 8) ℂ,
          (BDRISChannel.mk H G F).ilCost Θ ≠ 0 := by
  let ch0 : BDRISChannel 3 8 (fun _ ↦ 3) (fun _ ↦ 3) := BDRISChannel.mk (fun _ _ ↦ 0) G F
  have hdim : totalInterfDim (fun _ : Fin 3 ↦ 3) (fun _ : Fin 3 ↦ 3) = 54 := by
    rw [totalInterfDim_const]
  have hnot_surj : ¬ Function.Surjective (stackedChannelOp ch0) :=
    not_surjective_stackedChannelOp_three_user_eight_elem F G
  have hlt : (bdrisGram ch0).rank < 54 := by
    have hle : (bdrisGram ch0).rank ≤ 54 := by
      simpa [hdim] using (rank_bdrisGram_le ch0).trans (min_le_right _ _)
    refine lt_of_le_of_ne hle ?_
    intro heq
    apply hnot_surj
    exact (surjective_stackedChannelOp_iff_rank_bdrisGram ch0).mpr (heq.trans hdim.symm)
  refine ⟨hlt, ?_⟩
  rw [Function.Surjective, not_forall] at hnot_surj
  obtain ⟨y, hy⟩ := hnot_surj
  let H : Fin 3 → Fin 3 → Matrix (Fin 3) (Fin 3) ℂ := fun l k ↦
    if h : l ≠ k then -y ⟨(l, k), h⟩ else 0
  refine ⟨H, fun Θ hzero ↦ ?_⟩
  have hst := (ilCost_eq_zero_iff_stackedChannelOp (BDRISChannel.mk H G F) Θ).mp hzero
  apply hy
  refine ⟨Θ, ?_⟩
  ext ⟨⟨l, k⟩, hlk⟩ i j
  have h1 := congrFun (congrFun (congrFun hst ⟨(l, k), hlk⟩) i) j
  simpa [stackedChannelOp_apply, negDirectLinks_apply, H, hlk] using h1

/-- Non-vacuity / realizability witness for the `(3 × 3, 2)^3` MIMO-IC **pre-precoding** with
`M = 9 = ∑_{k=1}^3 N_{R_k}` BD-RIS elements (where `M ≥ 3` and `54 ≤ 81 = 9^2`): explicit
block-diagonal `(F, G)` yield full rank `54` and zero IL for every direct-link family `H`. -/
theorem exists_realizable_zero_il_three_user_nine_elem :
    ∃ (F : Fin 3 → Matrix (Fin 3) (Fin 9) ℂ) (G : Fin 3 → Matrix (Fin 3) (Fin 9) ℂ),
      (bdrisGram (BDRISChannel.mk (fun _ _ ↦ 0) G F)).rank = 54 ∧
      ∀ H : Fin 3 → Fin 3 → Matrix (Fin 3) (Fin 3) ℂ,
        ∃ Θ : Matrix (Fin 9) (Fin 9) ℂ, (BDRISChannel.mk H G F).ilCost Θ = 0 := by
  let F : Fin 3 → Matrix (Fin 3) (Fin 9) ℂ := fun k i m ↦
    if m.1 = 3 * k.1 + i.1 then 1 else 0
  let G : Fin 3 → Matrix (Fin 3) (Fin 9) ℂ := fun l j m ↦
    if m.1 = 3 * l.1 + j.1 then 1 else 0
  have hsurj :
      Function.Surjective (stackedChannelOp (BDRISChannel.mk (fun _ _ ↦ 0) G F)) := by
    intro y
    let Θ : Matrix (Fin 9) (Fin 9) ℂ := fun r c ↦
      let k : Fin 3 := ⟨r.1 / 3, by omega⟩
      let i : Fin 3 := ⟨r.1 % 3, by omega⟩
      let l : Fin 3 := ⟨c.1 / 3, by omega⟩
      let j : Fin 3 := ⟨c.1 % 3, by omega⟩
      if hlk : l ≠ k then y ⟨(l, k), hlk⟩ i j else 0
    refine ⟨Θ, ?_⟩
    ext ⟨⟨l, k⟩, hlk⟩ i j
    dsimp only at hlk
    simp only [stackedChannelOp_apply, Matrix.mul_apply]
    rw [Finset.sum_eq_single ⟨3 * l.1 + j.1, by omega⟩]
    · rw [Finset.sum_eq_single ⟨3 * k.1 + i.1, by omega⟩]
      · have hkd : (⟨(3 * k.1 + i.1) / 3, by omega⟩ : Fin 3) = k :=
          Fin.ext (by dsimp; omega)
        have hkm : (⟨(3 * k.1 + i.1) % 3, by omega⟩ : Fin 3) = i :=
          Fin.ext (by dsimp; omega)
        have hld : (⟨(3 * l.1 + j.1) / 3, by omega⟩ : Fin 3) = l :=
          Fin.ext (by dsimp; omega)
        have hlm : (⟨(3 * l.1 + j.1) % 3, by omega⟩ : Fin 3) = j :=
          Fin.ext (by dsimp; omega)
        simp only [Matrix.conjTranspose_apply]
        simp only [F, G, Θ, hkd, hkm, hld, hlm, ↓reduceIte, star_one, one_mul, mul_one]
        rw [dite_eq_left_of_eq_true (eq_true hlk)]
      · intro m _ hm
        have hne : m.1 ≠ 3 * k.1 + i.1 := fun h ↦ hm (Fin.ext h)
        simp only [F, hne, ↓reduceIte, zero_mul]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · intro n _ hn
      have hne : n.1 ≠ 3 * l.1 + j.1 := fun h ↦ hn (Fin.ext h)
      simp only [Matrix.conjTranspose_apply]
      simp only [G, hne, ↓reduceIte, star_zero, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  refine ⟨F, G, ?_, fun H ↦ ?_⟩
  · have hdim : totalInterfDim (fun _ : Fin 3 ↦ 3) (fun _ : Fin 3 ↦ 3) = 54 := by
      rw [totalInterfDim_const]
    exact ((surjective_stackedChannelOp_iff_rank_bdrisGram _).mp hsurj).trans hdim
  · exact (exists_unconstrained_bdris_zero_il_of_surjective
      (BDRISChannel.mk H G F) hsurj).2

/-- Non-vacuity / realizability witness for the `(3 × 3, 2)^3` MIMO-IC with `M = 8` BD-RIS
elements **after precoding/decoding** (`d = 2`, Remark 1): `∑_{l ≠ k} d_k d_l = 24 ≤ 64 = 8^2`
and explicit `2 × 8` effective channels `(Fbar, Gbar)` achieve full rank `24` and zero
post-precoding IL for every direct-link family `Hbar`. -/
theorem exists_realizable_zero_il_three_user_eight_elem_streams :
    ∃ (F : Fin 3 → Matrix (Fin 2) (Fin 8) ℂ) (G : Fin 3 → Matrix (Fin 2) (Fin 8) ℂ),
      (bdrisGram (BDRISChannel.mk (fun _ _ ↦ 0) G F)).rank = 24 ∧
      ∀ H : Fin 3 → Fin 3 → Matrix (Fin 2) (Fin 2) ℂ,
        ∃ Θ : Matrix (Fin 8) (Fin 8) ℂ, (BDRISChannel.mk H G F).ilCost Θ = 0 := by
  let F : Fin 3 → Matrix (Fin 2) (Fin 8) ℂ := fun k i m ↦
    if m.1 = 2 * k.1 + i.1 then 1 else 0
  let G : Fin 3 → Matrix (Fin 2) (Fin 8) ℂ := fun l j m ↦
    if m.1 = 2 * l.1 + j.1 then 1 else 0
  have hsurj :
      Function.Surjective (stackedChannelOp (BDRISChannel.mk (fun _ _ ↦ 0) G F)) := by
    intro y
    let Θ : Matrix (Fin 8) (Fin 8) ℂ := fun r c ↦
      if hr : r.1 < 6 then
        if hc : c.1 < 6 then
          let k : Fin 3 := ⟨r.1 / 2, by omega⟩
          let i : Fin 2 := ⟨r.1 % 2, by omega⟩
          let l : Fin 3 := ⟨c.1 / 2, by omega⟩
          let j : Fin 2 := ⟨c.1 % 2, by omega⟩
          if hlk : l ≠ k then y ⟨(l, k), hlk⟩ i j else 0
        else 0
      else 0
    refine ⟨Θ, ?_⟩
    ext ⟨⟨l, k⟩, hlk⟩ i j
    dsimp only at hlk
    simp only [stackedChannelOp_apply, Matrix.mul_apply]
    rw [Finset.sum_eq_single ⟨2 * l.1 + j.1, by omega⟩]
    · rw [Finset.sum_eq_single ⟨2 * k.1 + i.1, by omega⟩]
      · have hk_lt : 2 * k.1 + i.1 < 6 := by omega
        have hl_lt : 2 * l.1 + j.1 < 6 := by omega
        have hkd : (⟨(2 * k.1 + i.1) / 2, by omega⟩ : Fin 3) = k :=
          Fin.ext (by dsimp; omega)
        have hkm : (⟨(2 * k.1 + i.1) % 2, by omega⟩ : Fin 2) = i :=
          Fin.ext (by dsimp; omega)
        have hld : (⟨(2 * l.1 + j.1) / 2, by omega⟩ : Fin 3) = l :=
          Fin.ext (by dsimp; omega)
        have hlm : (⟨(2 * l.1 + j.1) % 2, by omega⟩ : Fin 2) = j :=
          Fin.ext (by dsimp; omega)
        simp only [Matrix.conjTranspose_apply]
        simp only [F, G, Θ, hk_lt, hl_lt, hkd, hkm, hld, hlm, ↓reduceIte, ↓reduceDIte, star_one,
          one_mul, mul_one]
        rw [dite_eq_left_of_eq_true (eq_true hlk)]
      · intro m _ hm
        have hne : m.1 ≠ 2 * k.1 + i.1 := fun h ↦ hm (Fin.ext h)
        simp only [F, hne, ↓reduceIte, zero_mul]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · intro n _ hn
      have hne : n.1 ≠ 2 * l.1 + j.1 := fun h ↦ hn (Fin.ext h)
      simp only [Matrix.conjTranspose_apply]
      simp only [G, hne, ↓reduceIte, star_zero, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  refine ⟨F, G, ?_, fun H ↦ ?_⟩
  · have hdim : totalInterfDim (fun _ : Fin 3 ↦ 2) (fun _ : Fin 3 ↦ 2) = 24 := by
      rw [totalInterfDim_const]
    exact ((surjective_stackedChannelOp_iff_rank_bdrisGram _).mp hsurj).trans hdim
  · exact (exists_unconstrained_bdris_zero_il_of_surjective
      (BDRISChannel.mk H G F) hsurj).2

end Papers.arxiv_2503_19547
