module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoyuan Cai, Sulaiman A. Alghunaim, Ali H.
   Sayed, "DAMA: A Unified Accelerated Approach for Decentralized Nonconvex Minimax
   Optimization-Part I: Algorithm Development and Results", arXiv:2512.13920,
   https://arxiv.org/abs/2512.13920. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Papers.arxiv_2512_13920.SpecialStrategies
import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Lagrange
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Primitive

/-!
# Combination Matrix Assumption and Network Spectral Decomposition

Perron–Frobenius mixing theory (`IsValidMixingMatrix`, `uHat`, `lamHat`, `mixingRate`),
Kronecker-lifted disagreement isometries (`UHatBlock`, `modeDiagMat`,
`exists_aeval_eq_sqrt_one_sub_augMixMat`), Assumption 4 (`CombinationMatrixAssumption`),
simultaneous spectral decompositions (`spectral_decomp_x`, `spectral_decomp_y`), spectral constants
(`lamMaxA`, `invLamMinBSq`), and Table 2 verifications for **DAMA** (`arXiv:2512.13920v1`,
Sections 3.1–3.3 and Table 2). Note: line 1648 writes `\lambda_{b_x}` for `\lambda_{a_y}` in
`\lambda_a`; `lamMaxA` formalizes `\max\{\lambda_{a_x}, \lambda_{a_y}\}`.
-/

public section
namespace Papers.arxiv_2512_13920
open scoped Matrix MatrixOrder Polynomial RealInnerProductSpace Matrix.Norms.L2Operator Kronecker
noncomputable section

/-! ### 1. Valid Mixing Matrices & Perron–Frobenius Mixing Rate -/

section MixingSpectrum
variable {K : ℕ}

/-- Symmetric, doubly stochastic, primitive `K × K` mixing matrix (Assumption 4). -/
def IsValidMixingMatrix (W : Matrix (Fin K) (Fin K) ℝ) : Prop :=
  W.IsSymm ∧ W ∈ doublyStochastic ℝ (Fin K) ∧ W.IsPrimitive
@[grind =] theorem isValidMixingMatrix_iff (W : Matrix (Fin K) (Fin K) ℝ) :
    IsValidMixingMatrix W ↔ W.IsSymm ∧ W ∈ doublyStochastic ℝ (Fin K) ∧ W.IsPrimitive := by rfl

private lemma mul_apply_nonneg {A B : Matrix (Fin K) (Fin K) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j) (i j : Fin K) : 0 ≤ (A * B) i j := by
  rw [Matrix.mul_apply]; exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hA i k) (hB k j)
private lemma mul_apply_ge_term {A B : Matrix (Fin K) (Fin K) ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hB : ∀ i j, 0 ≤ B i j) (i k j : Fin K) : A i k * B k j ≤ (A * B) i j := by
  rw [Matrix.mul_apply]
  exact Finset.single_le_sum (fun l _ ↦ mul_nonneg (hA i l) (hB l j)) (Finset.mem_univ k)
private lemma pow_diag_pos {W : Matrix (Fin K) (Fin K) ℝ}
    (hW : ∀ i j, 0 ≤ W i j) {i₀ : Fin K} (hi₀ : 0 < W i₀ i₀) : ∀ n : ℕ, 0 < (W ^ n) i₀ i₀
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ]; exact lt_of_lt_of_le (mul_pos (pow_diag_pos hW hi₀ n) hi₀)
      (mul_apply_ge_term (Matrix.pow_apply_nonneg hW n) hW i₀ i₀ i₀)

theorem isPrimitive_of_isIrreducible_and_diag_pos {W : Matrix (Fin K) (Fin K) ℝ}
    (hIrr : W.IsIrreducible) (hDiag : ∃ i : Fin K, 0 < W i i) : W.IsPrimitive := by
  obtain ⟨i₀, hi₀⟩ := hDiag; have hnn := hIrr.nonneg
  choose a _ ha using fun i : Fin K ↦ ((Matrix.isIrreducible_iff_exists_pow_pos hnn).mp hIrr) i i₀
  choose b _ hb using fun j : Fin K ↦ ((Matrix.isIrreducible_iff_exists_pow_pos hnn).mp hIrr) i₀ j
  let N : ℕ := ∑ i : Fin K, a i + ∑ j : Fin K, b j + 1
  refine ⟨hnn, N, Nat.succ_pos _, fun i j ↦ ?_⟩
  have hai := Finset.single_le_sum (fun x _ ↦ Nat.zero_le (a x)) (Finset.mem_univ i)
  have hbj := Finset.single_le_sum (fun y _ ↦ Nat.zero_le (b y)) (Finset.mem_univ j)
  let m : ℕ := N - a i - b j; rw [show N = a i + m + b j by omega, pow_add, pow_add]
  have s1 := mul_apply_ge_term (mul_apply_nonneg (Matrix.pow_apply_nonneg hnn (a i))
    (Matrix.pow_apply_nonneg hnn m)) (Matrix.pow_apply_nonneg hnn (b j)) i i₀ j
  have s2 := mul_apply_ge_term (Matrix.pow_apply_nonneg hnn (a i))
    (Matrix.pow_apply_nonneg hnn m) i i₀ i₀
  exact lt_of_lt_of_le (mul_pos (mul_pos (ha i) (pow_diag_pos hnn hi₀ m)) (hb j))
    (le_trans (mul_le_mul_of_nonneg_right s2 (le_of_lt (hb j))) s1)

private lemma isHermitian_of_isSymm {ι : Type*} {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    A.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hA.eq]
private def onesLocalVec (K : ℕ) : LocalVec K := WithLp.toLp 2 (1 : Fin K → ℝ)
private lemma matAct_onesLocalVec {W : Matrix (Fin K) (Fin K) ℝ}
    (hDS : W ∈ doublyStochastic ℝ (Fin K)) : matAct W (onesLocalVec K) = onesLocalVec K := by
  ext i; exact congrFun (mulVec_one_of_mem_doublyStochastic hDS) i
private lemma collinear_ones_of_eigenvalue_one {W : Matrix (Fin K) (Fin K) ℝ}
    (hW : IsValidMixingMatrix W) {k : Fin K} (hk : (isHermitian_of_isSymm hW.1).eigenvalues k = 1) :
    ∃ c : ℝ, c ≠ 0 ∧ (isHermitian_of_isSymm hW.1).eigenvectorBasis k = c • onesLocalVec K := by
  set hHerm := isHermitian_of_isSymm hW.1; set b := hHerm.eigenvectorBasis
  obtain ⟨m, _, hWm⟩ := hW.2.2.exists_pos_pow
  have h1_pow : (W ^ m) *ᵥ (1 : Fin K → ℝ) = (1 : ℝ) • (1 : Fin K → ℝ) := by
    simpa using Matrix.pow_mulVec_eq_pow_smul
      (by simpa using mulVec_one_of_mem_doublyStochastic hW.2.1 :
        W *ᵥ (1 : Fin K → ℝ) = (1 : ℝ) • (1 : Fin K → ℝ)) m
  have hbk_pow : (W ^ m) *ᵥ (b k).ofLp = (1 : ℝ) • (b k).ofLp := by
    have hb : W *ᵥ (b k).ofLp = (1 : ℝ) • (b k).ofLp := hk ▸ hHerm.mulVec_eigenvectorBasis k
    have hp := Matrix.pow_mulVec_eq_pow_smul hb m; rwa [one_pow] at hp
  obtain ⟨c, hc⟩ := Matrix.exists_eq_smul_of_mulVec_eq_smul hWm
    (fun _ ↦ by simp only [Pi.one_apply, zero_lt_one]) h1_pow hbk_pow
  have hbk_eq : b k = c • onesLocalVec K := by ext i; exact congrFun hc i
  refine ⟨c, fun hc0 ↦ ?_, hbk_eq⟩; have hnorm : ‖b k‖ = 1 := b.orthonormal.1 k
  rw [hbk_eq, hc0, zero_smul, norm_zero] at hnorm; norm_num at hnorm
private lemma exists_unique_eigenvalue_one {W : Matrix (Fin K) (Fin K) ℝ}
    (hW : IsValidMixingMatrix W) (hK : 0 < K) :
    ∃! k₀ : Fin K, (isHermitian_of_isSymm hW.1).eigenvalues k₀ = 1 := by
  set hHerm := isHermitian_of_isSymm hW.1; set b := hHerm.eigenvectorBasis
  set ev := hHerm.eigenvalues
  have hones_ne : onesLocalVec K ≠ 0 := fun h0 ↦ by
    have h1 := congrFun (congrArg WithLp.ofLp h0) ⟨0, hK⟩; simp [onesLocalVec] at h1
  have hmat_b : ∀ k : Fin K, matAct W (b k) = ev k • b k := fun k ↦ by
    ext i; exact congrFun (hHerm.mulVec_eigenvectorBasis k) i
  obtain ⟨k₀, hk₀_inner⟩ : ∃ k₀ : Fin K, ⟪b k₀, onesLocalVec K⟫ ≠ 0 := by
    by_contra! hall; exact hones_ne (b.repr.injective (by ext k; simp [b.repr_apply_apply, hall k]))
  have hk₀_ev : ev k₀ = 1 := mul_right_cancel₀ hk₀_inner <| by
    calc ev k₀ * ⟪b k₀, onesLocalVec K⟫ = ⟪matAct W (b k₀), onesLocalVec K⟫ := by
          rw [hmat_b k₀, inner_smul_left]; rfl
      _ = 1 * ⟪b k₀, onesLocalVec K⟫ := by
        rw [inner_matAct_left W, hW.1.eq, matAct_onesLocalVec hW.2.1, one_mul]
  refine ⟨k₀, hk₀_ev, fun k hk ↦ ?_⟩; by_contra hne
  obtain ⟨c₀, hc₀_ne, hc₀⟩ := collinear_ones_of_eigenvalue_one hW hk₀_ev
  obtain ⟨c, hc_ne, hc⟩ := collinear_ones_of_eigenvalue_one hW hk
  have horth : ⟪b k, b k₀⟫ = 0 := b.orthonormal.2 hne
  rw [hc, hc₀, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq] at horth
  exact mul_ne_zero hc_ne (mul_ne_zero hc₀_ne (pow_ne_zero 2 (norm_ne_zero_iff.mpr hones_ne))) horth
private def perronIndex {W : Matrix (Fin K) (Fin K) ℝ} (hW : IsValidMixingMatrix W) (hK : 0 < K) :
    Fin K := (exists_unique_eigenvalue_one hW hK).choose
private lemma perronIndex_spec {W : Matrix (Fin K) (Fin K) ℝ} (hW : IsValidMixingMatrix W)
    (hK : 0 < K) : (isHermitian_of_isSymm hW.1).eigenvalues (perronIndex hW hK) = 1 ∧
      ∀ k : Fin K, (isHermitian_of_isSymm hW.1).eigenvalues k = 1 → k = perronIndex hW hK :=
  (exists_unique_eigenvalue_one hW hK).choose_spec
private def nonConsensusEquiv (k₀ : Fin K) : Fin (K - 1) ≃ {k : Fin K // k ≠ k₀} :=
  (Fintype.equivFinOfCardEq (by simp [Fintype.card_subtype_compl])).symm
/-- Orthonormal non-consensus eigenvectors `u_2, …, u_K ∈ ℝ^K` of `W` (`0` if invalid). -/
def uHat (W : Matrix (Fin K) (Fin K) ℝ) (m : Fin (K - 1)) : LocalVec K := by
  classical
  exact if h : IsValidMixingMatrix W then
    (isHermitian_of_isSymm h.1).eigenvectorBasis
      ((nonConsensusEquiv (perronIndex h (by have := m.isLt; omega)) m).1) else 0
/-- Non-consensus eigenvalues `λ_2, …, λ_K ∈ ℝ` of `W` corresponding to `uHat W`. -/
def lamHat (W : Matrix (Fin K) (Fin K) ℝ) (m : Fin (K - 1)) : ℝ := by
  classical
  exact if h : IsValidMixingMatrix W then
    (isHermitian_of_isSymm h.1).eigenvalues
      ((nonConsensusEquiv (perronIndex h (by have := m.isLt; omega)) m).1) else 0
private lemma uHat_eq_of_valid {W : Matrix (Fin K) (Fin K) ℝ} (hW : IsValidMixingMatrix W)
    (m : Fin (K - 1)) : uHat W m = (isHermitian_of_isSymm hW.1).eigenvectorBasis
      ((nonConsensusEquiv (perronIndex hW (by have := m.isLt; omega)) m).1) := by
  unfold uHat; split_ifs; rfl
private lemma lamHat_eq_of_valid {W : Matrix (Fin K) (Fin K) ℝ} (hW : IsValidMixingMatrix W)
    (m : Fin (K - 1)) : lamHat W m = (isHermitian_of_isSymm hW.1).eigenvalues
      ((nonConsensusEquiv (perronIndex hW (by have := m.isLt; omega)) m).1) := by
  unfold lamHat; split_ifs; rfl
theorem orthonormal_uHat {W : Matrix (Fin K) (Fin K) ℝ} (hW : IsValidMixingMatrix W) :
    Orthonormal ℝ (uHat W) := by
  rw [orthonormal_iff_ite]; intro m₁ m₂; have hK : 0 < K := by have := m₁.isLt; omega
  rw [uHat_eq_of_valid hW m₁, uHat_eq_of_valid hW m₂]
  set e := nonConsensusEquiv (perronIndex hW hK)
  simpa [Subtype.val_injective.eq_iff.trans e.injective.eq_iff] using
    orthonormal_iff_ite.mp (isHermitian_of_isSymm hW.1).eigenvectorBasis.orthonormal
      (e m₁).1 (e m₂).1
theorem inner_uHat_ones_eq_zero {W : Matrix (Fin K) (Fin K) ℝ}
    (hW : IsValidMixingMatrix W) (m : Fin (K - 1)) :
    ⟪uHat W m, WithLp.toLp 2 (fun _ : Fin K ↦ (1 : ℝ))⟫ = 0 := by
  change ⟪uHat W m, onesLocalVec K⟫ = 0; have hK : 0 < K := by have := m.isLt; omega
  rw [uHat_eq_of_valid hW m]; set b := (isHermitian_of_isSymm hW.1).eigenvectorBasis
  obtain ⟨c₀, hc₀_ne, hc₀⟩ := collinear_ones_of_eigenvalue_one hW (perronIndex_spec hW hK).1
  have horth : ⟪b (nonConsensusEquiv (perronIndex hW hK) m).1, b (perronIndex hW hK)⟫ = 0 :=
    b.orthonormal.2 (nonConsensusEquiv (perronIndex hW hK) m).2
  rw [hc₀, inner_smul_right] at horth
  exact (mul_eq_zero.mp horth).resolve_left hc₀_ne
theorem sum_uHat_eq_zero {W : Matrix (Fin K) (Fin K) ℝ} (hW : IsValidMixingMatrix W)
    (m : Fin (K - 1)) : ∑ k : Fin K, uHat W m k = 0 := by
  simpa [PiLp.inner_apply] using inner_uHat_ones_eq_zero hW m
theorem matAct_uHat {W : Matrix (Fin K) (Fin K) ℝ} (hW : IsValidMixingMatrix W) (m : Fin (K - 1)) :
    matAct W (uHat W m) = lamHat W m • uHat W m := by
  rw [uHat_eq_of_valid hW m, lamHat_eq_of_valid hW m]
  ext i; exact congrFun ((isHermitian_of_isSymm hW.1).mulVec_eigenvectorBasis _) i
theorem abs_lamHat_lt_one {W : Matrix (Fin K) (Fin K) ℝ} (hW : IsValidMixingMatrix W)
    (m : Fin (K - 1)) : |lamHat W m| < 1 := by
  have hK : 0 < K := by have := m.isLt; omega
  rw [lamHat_eq_of_valid hW m]; set hHerm := isHermitian_of_isSymm hW.1
  set k := (nonConsensusEquiv (perronIndex hW hK) m).1
  have hev_ne : hHerm.eigenvalues k ≠ 1 := fun hev ↦
    (nonConsensusEquiv (perronIndex hW hK) m).2 ((perronIndex_spec hW hK).2 k hev)
  let z : Fin K → ℂ := fun i ↦ ((hHerm.eigenvectorBasis k i : ℝ) : ℂ)
  have hz_ne : z ≠ 0 := fun hz0 ↦ by
    have hb0 : hHerm.eigenvectorBasis k = 0 := by
      ext i; exact Complex.ofReal_eq_zero.mp (congrFun hz0 i)
    have hnorm := hHerm.eigenvectorBasis.orthonormal.1 k; rw [hb0, norm_zero] at hnorm
    norm_num at hnorm
  have hWz : W.map ((↑) : ℝ → ℂ) *ᵥ z = (hHerm.eigenvalues k : ℂ) • z := by
    ext i; have hreal := congrFun (hHerm.mulVec_eigenvectorBasis k) i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, z]
      at hreal ⊢; exact_mod_cast hreal
  have hW1 : W *ᵥ (1 : Fin K → ℝ) = (1 : ℝ) • (1 : Fin K → ℝ) := by
    rw [one_smul]; exact mulVec_one_of_mem_doublyStochastic hW.2.1
  simpa [Complex.norm_real, Real.norm_eq_abs] using hW.2.2.norm_lt_of_mulVec_eq_smul
    (fun _ ↦ by simp only [Pi.one_apply, zero_lt_one]) hW1 hz_ne hWz (by exact_mod_cast hev_ne)

/-- Network mixing rate `λ = max_{m = 2, …, K} |λ_m|` (`0` when `K ≤ 1`, line 1158). -/
def mixingRate (W : Matrix (Fin K) (Fin K) ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin (K - 1))).Nonempty then
    Finset.univ.sup' h (fun m ↦ |lamHat W m|) else 0
theorem mixingRate_def (W : Matrix (Fin K) (Fin K) ℝ) :
    mixingRate W = if h : (Finset.univ : Finset (Fin (K - 1))).Nonempty then
      Finset.univ.sup' h (fun m ↦ |lamHat W m|) else 0 := by rfl
theorem mixingRate_nonneg (W : Matrix (Fin K) (Fin K) ℝ) : 0 ≤ mixingRate W := by
  rw [mixingRate_def]; split_ifs with h
  · obtain ⟨m, hm⟩ := h; exact le_trans (abs_nonneg _) (Finset.le_sup' (fun m ↦ |lamHat W m|) hm)
  · exact le_rfl
theorem abs_lamHat_le_mixingRate (W : Matrix (Fin K) (Fin K) ℝ) (m : Fin (K - 1)) :
    |lamHat W m| ≤ mixingRate W := by
  rw [mixingRate_def]; split_ifs with h
  · exact Finset.le_sup' (fun m ↦ |lamHat W m|) (Finset.mem_univ m)
  · exact (h ⟨m, Finset.mem_univ m⟩).elim
theorem mixingRate_lt_one {W : Matrix (Fin K) (Fin K) ℝ} (hW : IsValidMixingMatrix W) :
    mixingRate W < 1 := by
  rw [mixingRate_def]; split_ifs with h
  · exact (Finset.sup'_lt_iff h).mpr fun m _ ↦ abs_lamHat_lt_one hW m
  · exact zero_lt_one
end MixingSpectrum

/-- Concrete `2 × 2` symmetric doubly stochastic mixing matrix `[[p, 1 - p], [1 - p, p]]`. -/
def twoAgentMixMat (p : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then p else 1 - p
theorem twoAgentMixMat_def (p : ℝ) :
    twoAgentMixMat p = Matrix.of fun i j ↦ if i = j then p else 1 - p := by rfl
@[simp, grind =] theorem twoAgentMixMat_apply (p : ℝ) (i j : Fin 2) :
    twoAgentMixMat p i j = if i = j then p else 1 - p := by rfl
theorem isValidMixingMatrix_twoAgentMixMat {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    IsValidMixingMatrix (twoAgentMixMat p) := by
  refine ⟨by ext i j; simp [twoAgentMixMat_apply, eq_comm], ?_, ?_⟩
  · rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j ↦ by simp only [twoAgentMixMat_apply]; split_ifs <;> linarith,
      fun i ↦ by fin_cases i <;> simp [Fin.sum_univ_two],
      fun j ↦ by fin_cases j <;> simp [Fin.sum_univ_two]⟩
  · refine ⟨fun i j ↦ by simp only [twoAgentMixMat_apply]; split_ifs <;> linarith,
      1, zero_lt_one, fun i j ↦ by rw [pow_one, twoAgentMixMat_apply]; split_ifs <;> linarith⟩

/-! ### 2. Non-Consensus Block Isometry & Polynomial Diagonalization -/

/-- Reduced `(K - 1) d`-dimensional Euclidean block space of network disagreement modes. -/
abbrev ReducedBlockVec (K d : ℕ) : Type := EuclideanSpace ℝ (Fin (K - 1) × Fin d)
/-- Square matrix acting on `ReducedBlockVec K d`. -/
abbrev ReducedBlockMat (K d : ℕ) : Type := Matrix (Fin (K - 1) × Fin d) (Fin (K - 1) × Fin d) ℝ

section BlockIsometry
variable {K d : ℕ} {W : Matrix (Fin K) (Fin K) ℝ}

/-- `K × (K - 1)` matrix `Û` with columns `uHat W m` (Section 3.2, line 1195). -/
def UHatMat (W : Matrix (Fin K) (Fin K) ℝ) : Matrix (Fin K) (Fin (K - 1)) ℝ :=
  Matrix.of fun k m ↦ uHat W m k
theorem UHatMat_def (W : Matrix (Fin K) (Fin K) ℝ) :
    UHatMat W = Matrix.of fun k m ↦ uHat W m k := by rfl
@[simp, grind =] theorem UHatMat_apply (W : Matrix (Fin K) (Fin K) ℝ)
    (k : Fin K) (m : Fin (K - 1)) : UHatMat W k m = uHat W m k := by rfl
/-- Kronecker-lifted non-consensus block isometry `𝒰̂ = Û ⊗ₖ I_d` (Section 3.2, line 1248). -/
def UHatBlock (W : Matrix (Fin K) (Fin K) ℝ) (d : ℕ) :
    Matrix (Fin K × Fin d) (Fin (K - 1) × Fin d) ℝ := UHatMat W ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)
theorem UHatBlock_def (W : Matrix (Fin K) (Fin K) ℝ) (d : ℕ) :
    UHatBlock W d = UHatMat W ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) := by rfl
/-- Mode-replicated diagonal block matrix `diag(lam) ⊗ₖ I_d` (Section 3.2, lines 1246 and 1302). -/
def modeDiagMat {m : ℕ} (lam : Fin m → ℝ) (d : ℕ) : Matrix (Fin m × Fin d) (Fin m × Fin d) ℝ :=
  Matrix.diagonal (fun q : Fin m × Fin d ↦ lam q.1)
theorem modeDiagMat_def {m : ℕ} (lam : Fin m → ℝ) (d : ℕ) :
    modeDiagMat lam d = Matrix.diagonal (fun q : Fin m × Fin d ↦ lam q.1) := by rfl
@[simp, grind =] theorem modeDiagMat_apply {m : ℕ} (lam : Fin m → ℝ) (d : ℕ)
    (p q : Fin m × Fin d) : modeDiagMat lam d p q = if p = q then lam p.1 else 0 := by
  rw [modeDiagMat_def, Matrix.diagonal_apply]
@[simp] theorem modeDiagMat_transpose {m : ℕ} (lam : Fin m → ℝ) (d : ℕ) :
    (modeDiagMat lam d)ᵀ = modeDiagMat lam d := by rw [modeDiagMat_def, Matrix.diagonal_transpose]
@[simp] theorem modeDiagMat_one (m d : ℕ) : modeDiagMat (fun _ : Fin m ↦ (1 : ℝ)) d = 1 := by
  rw [modeDiagMat_def]; exact Matrix.diagonal_one
theorem modeDiagMat_mul {m : ℕ} (lam₁ lam₂ : Fin m → ℝ) (d : ℕ) :
    modeDiagMat lam₁ d * modeDiagMat lam₂ d = modeDiagMat (fun i ↦ lam₁ i * lam₂ i) d := by
  rw [modeDiagMat_def, modeDiagMat_def, modeDiagMat_def, Matrix.diagonal_mul_diagonal]
theorem modeDiagMat_eq_kronecker {m : ℕ} (lam : Fin m → ℝ) (d : ℕ) :
    modeDiagMat lam d = Matrix.diagonal lam ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [modeDiagMat_apply, Prod.mk.injEq, Matrix.kroneckerMap_apply, Matrix.diagonal_apply,
    Matrix.one_apply]; split_ifs <;> simp_all
theorem norm_modeDiagMat_le {m : ℕ} {lam : Fin m → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hlam : ∀ i : Fin m, |lam i| ≤ C) : ‖modeDiagMat lam d‖ ≤ C := by
  rw [modeDiagMat_def, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg hC).mpr fun q ↦ by simpa [Real.norm_eq_abs] using hlam q.1
theorem UHatMat_transpose_mul_self (hW : IsValidMixingMatrix W) : (UHatMat W)ᵀ * UHatMat W = 1 := by
  ext m₁ m₂; have horth := orthonormal_iff_ite.mp (orthonormal_uHat hW) m₁ m₂
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at horth
  simpa [Matrix.mul_apply, Matrix.one_apply, mul_comm] using horth
theorem UHatMat_mul_transpose_self [NeZero K] (hW : IsValidMixingMatrix W) :
    UHatMat W * (UHatMat W)ᵀ = 1 - (K : ℝ)⁻¹ • onesMat K := by
  have hK : 0 < K := NeZero.pos K; set hHerm := isHermitian_of_isSymm hW.1
  set b := hHerm.eigenvectorBasis; set k₀ := perronIndex hW hK; set e := nonConsensusEquiv k₀
  obtain ⟨c, _, hc⟩ := collinear_ones_of_eigenvalue_one hW (perronIndex_spec hW hK).1
  have hbk₀ : ∀ i : Fin K, b k₀ i = c := fun i ↦ by
    simpa [onesLocalVec] using congrArg (fun v : LocalVec K ↦ v i) hc
  have hc_sq : c ^ 2 = (K : ℝ)⁻¹ := by
    have hnorm : ‖b k₀‖ ^ 2 = 1 := by rw [b.orthonormal.1 k₀, one_pow]
    rw [EuclideanSpace.real_norm_sq_eq] at hnorm
    simp only [hbk₀, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hnorm
    exact eq_inv_of_mul_eq_one_right hnorm
  have hU_mul : (hHerm.eigenvectorUnitary : Matrix (Fin K) (Fin K) ℝ) *
      (hHerm.eigenvectorUnitary : Matrix (Fin K) (Fin K) ℝ)ᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hHerm.eigenvectorUnitary
  ext i j; have hij := congrFun (congrFun hU_mul i) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.IsHermitian.eigenvectorUnitary_apply] at hij
  have hsum_compl : ∑ m : Fin (K - 1), b (e m).1 i * b (e m).1 j =
      (∑ k : Fin K, b k i * b k j) - b k₀ i * b k₀ j := by
    rw [e.sum_comp (fun x : {k : Fin K // k ≠ k₀} ↦ b x.1 i * b x.1 j)]
    have hsplit := Finset.add_sum_erase Finset.univ (fun k ↦ b k i * b k j) (Finset.mem_univ k₀)
    have herase : ∑ x : {k : Fin K // k ≠ k₀}, b x.1 i * b x.1 j =
        ∑ k ∈ Finset.univ.erase k₀, b k i * b k j :=
      (Finset.sum_subtype (Finset.univ.erase k₀) (fun k ↦ by simp) (fun k ↦ b k i * b k j)).symm
    linarith
  simp only [Matrix.mul_apply, Matrix.transpose_apply, UHatMat_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, onesMat_apply, mul_one]
  simp_rw [uHat_eq_of_valid hW]; rw [hsum_compl, hij, hbk₀ i, hbk₀ j, ← sq, hc_sq]
theorem UHatBlock_transpose_mul_self (hW : IsValidMixingMatrix W) (d : ℕ) :
    (UHatBlock W d)ᵀ * UHatBlock W d = 1 := by
  rw [UHatBlock_def, ← Matrix.kroneckerMap_transpose, Matrix.transpose_one,
    ← Matrix.mul_kronecker_mul, UHatMat_transpose_mul_self hW, mul_one, Matrix.one_kronecker_one]
theorem UHatBlock_mul_transpose_self [NeZero K] (hW : IsValidMixingMatrix W) (d : ℕ) :
    UHatBlock W d * (UHatBlock W d)ᵀ = 1 - consensusMat K d := by
  rw [UHatBlock_def, ← Matrix.kroneckerMap_transpose, Matrix.transpose_one,
    ← Matrix.mul_kronecker_mul, UHatMat_mul_transpose_self hW, mul_one, consensusMat_def]
  ext ⟨k₁, j₁⟩ ⟨k₂, j₂⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, Prod.mk.injEq]; split_ifs <;> simp_all
@[simp] theorem matAct_UHatBlock_transpose_consensusVec (hW : IsValidMixingMatrix W)
    (xBar : LocalVec d) : matAct (UHatBlock W d)ᵀ (consensusVec K xBar) = 0 := by
  ext ⟨m, j⟩; simp only [ofLp_matAct, UHatBlock_def, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Matrix.kroneckerMap_apply, UHatMat_apply, Matrix.one_apply,
    consensusVec_def, blockCol_apply, Fintype.sum_prod_type, PiLp.zero_apply]
  have hrow : ∀ k : Fin K, (∑ l : Fin d, (uHat W m k * if l = j then (1 : ℝ) else 0) * xBar l) =
      uHat W m k * xBar j := fun k ↦ by simp [mul_ite, Finset.sum_ite_eq']
  simp_rw [hrow, ← Finset.sum_mul, sum_uHat_eq_zero hW m, zero_mul]
theorem norm_matAct_UHatBlock (hW : IsValidMixingMatrix W) (v : ReducedBlockVec K d) :
    ‖matAct (UHatBlock W d) v‖ = ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, inner_matAct_left, ← matAct_mul,
    UHatBlock_transpose_mul_self hW d, matAct_one, real_inner_self_eq_norm_sq]
theorem matAct_UHatBlock_matAct_transpose [NeZero K] (hW : IsValidMixingMatrix W)
    (X : BlockVec K d) :
    matAct (UHatBlock W d) (matAct (UHatBlock W d)ᵀ X) = X - consensusVec K (centroid X) := by
  rw [← matAct_mul, UHatBlock_mul_transpose_self hW d, matAct_sub_left, matAct_one,
    matAct_consensusMat]
theorem norm_matAct_UHatBlock_transpose_sq [NeZero K] (hW : IsValidMixingMatrix W)
    (X : BlockVec K d) :
    ‖matAct (UHatBlock W d)ᵀ X‖ ^ 2 = ‖X - consensusVec K (centroid X)‖ ^ 2 := by
  rw [← norm_matAct_UHatBlock hW (matAct (UHatBlock W d)ᵀ X),
    matAct_UHatBlock_matAct_transpose hW X]
theorem norm_matAct_UHatBlock_transpose_le [NeZero K] (hW : IsValidMixingMatrix W)
    (X : BlockVec K d) : ‖matAct (UHatBlock W d)ᵀ X‖ ≤ ‖X‖ := by
  have hsq : ‖matAct (UHatBlock W d)ᵀ X‖ ^ 2 ≤ ‖X‖ ^ 2 := by
    rw [norm_matAct_UHatBlock_transpose_sq hW X, norm_sq_eq_consensus_add_disagreement X]
    have hnn : 0 ≤ (K : ℝ) * ‖centroid X‖ ^ 2 := by positivity
    linarith
  nlinarith [norm_nonneg (matAct (UHatBlock W d)ᵀ X), norm_nonneg X]

private lemma aeval_mul_of_mul_diagonal {m n : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {V : Matrix (Fin m) (Fin n) ℝ} {lam : Fin n → ℝ} (hAV : A * V = V * Matrix.diagonal lam)
    (p : ℝ[X]) : Polynomial.aeval A p * V = V * Matrix.diagonal (fun j ↦ p.eval (lam j)) := by
  have hpow : ∀ k : ℕ, A ^ k * V = V * Matrix.diagonal (fun j ↦ lam j ^ k) := fun k ↦ by
    induction k with
    | zero => simp [pow_zero]
    | succ k ih =>
      rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, hAV, Matrix.mul_assoc,
        Matrix.diagonal_mul_diagonal]; simp only [pow_succ']
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Matrix.add_mul, hp, hq, ← Matrix.mul_add]; congr 1; ext i j
    simp [Matrix.diagonal_apply, Polynomial.eval_add, ite_add_zero]
  | monomial k c =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      Matrix.smul_mul, hpow k, ← Matrix.mul_smul]; congr 1; ext i j
    simp [Matrix.diagonal_apply, Polynomial.eval_monomial]
private lemma isSymm_aeval {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) (p : ℝ[X]) : (Polynomial.aeval A p).IsSymm := by
  have hpow : ∀ n : ℕ, (A ^ n).IsSymm := fun n ↦ by
    induction n with
    | zero => exact Matrix.isSymm_one
    | succ n ih =>
      calc (A ^ (n + 1))ᵀ = (A * A ^ n)ᵀ := by rw [pow_succ']
        _ = A ^ (n + 1) := by rw [Matrix.transpose_mul, ih.eq, hA.eq, ← pow_succ]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, Matrix.IsSymm, Matrix.transpose_add, hp.eq, hq.eq]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      Matrix.IsSymm, Matrix.transpose_smul, (hpow n).eq]
private lemma augMixMat_aeval (W : Matrix (Fin K) (Fin K) ℝ) (d : ℕ) (p : ℝ[X]) :
    augMixMat (Polynomial.aeval W p) d = Polynomial.aeval (augMixMat W d) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, augMixMat_add, hp, hq]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, smul_mul_assoc, one_mul, one_mul,
      augMixMat_smul, augMixMat_pow]

theorem aeval_augMixMat_mul_UHatBlock (hW : IsValidMixingMatrix W) (d : ℕ) (p : ℝ[X]) :
    Polynomial.aeval (augMixMat W d) p * UHatBlock W d =
      UHatBlock W d * modeDiagMat (fun m ↦ p.eval (lamHat W m)) d := by
  have hWU : W * UHatMat W = UHatMat W * Matrix.diagonal (lamHat W) := by
    ext i m; rw [Matrix.mul_diagonal, Matrix.mul_apply, UHatMat_apply]
    simpa [matAct_def, Matrix.mulVec, dotProduct, mul_comm] using
      congrArg (fun v : LocalVec K ↦ v i) (matAct_uHat hW m)
  rw [← augMixMat_aeval, augMixMat_def, UHatBlock_def, ← Matrix.mul_kronecker_mul,
    aeval_mul_of_mul_diagonal hWU p, Matrix.mul_kronecker_mul, ← modeDiagMat_eq_kronecker,
    ← UHatBlock_def]
theorem UHatBlock_transpose_mul_aeval_augMixMat_mul_UHatBlock (hW : IsValidMixingMatrix W)
    (d : ℕ) (p : ℝ[X]) : (UHatBlock W d)ᵀ * Polynomial.aeval (augMixMat W d) p * UHatBlock W d =
      modeDiagMat (fun m ↦ p.eval (lamHat W m)) d := by
  rw [Matrix.mul_assoc, aeval_augMixMat_mul_UHatBlock hW d p, ← Matrix.mul_assoc,
    UHatBlock_transpose_mul_self hW d, Matrix.one_mul]
theorem UHatBlock_transpose_mul_aeval_augMixMat (hW : IsValidMixingMatrix W) (d : ℕ) (p : ℝ[X]) :
    (UHatBlock W d)ᵀ * Polynomial.aeval (augMixMat W d) p =
      modeDiagMat (fun m ↦ p.eval (lamHat W m)) d * (UHatBlock W d)ᵀ := by
  rw [← (isSymm_aeval (isSymm_augMixMat hW.1 d) p).eq, ← Matrix.transpose_mul,
    aeval_augMixMat_mul_UHatBlock hW d p, Matrix.transpose_mul, modeDiagMat_transpose]

theorem exists_aeval_eq_sqrt_one_sub_augMixMat (hW : IsValidMixingMatrix W) (d : ℕ) :
    ∃ q : ℝ[X], CFC.sqrt ((1 : BlockMat K d) - augMixMat W d) = Polynomial.aeval (augMixMat W d) q ∧
      ∀ m : Fin (K - 1), q.eval (lamHat W m) = Real.sqrt (1 - lamHat W m) := by
  set hHerm := isHermitian_of_isSymm hW.1; set ev := hHerm.eigenvalues
  set U : Matrix (Fin K) (Fin K) ℝ := (hHerm.eigenvectorUnitary : Matrix (Fin K) (Fin K) ℝ)
  have hU_mul_tr : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hHerm.eigenvectorUnitary
  have hWU : W * U = U * Matrix.diagonal ev := by
    ext i k; rw [Matrix.mul_diagonal, Matrix.mul_apply]
    simp_rw [show ∀ x y, U x y = hHerm.eigenvectorBasis y x from hHerm.eigenvectorUnitary_apply]
    simpa [ev, Matrix.mulVec, dotProduct, mul_comm] using
      congrFun (hHerm.mulVec_eigenvectorBasis k) i
  have haeval_eq : ∀ p₁ p₂ : ℝ[X], (∀ k, p₁.eval (ev k) = p₂.eval (ev k)) →
      Polynomial.aeval W p₁ = Polynomial.aeval W p₂ := fun p₁ p₂ hp ↦ by
    rw [← mul_one (Polynomial.aeval W p₁), ← mul_one (Polynomial.aeval W p₂), ← hU_mul_tr,
      ← mul_assoc, ← mul_assoc, aeval_mul_of_mul_diagonal hWU, aeval_mul_of_mul_diagonal hWU]
    simp_rw [hp]
  have hev_le_one : ∀ k : Fin K, ev k ≤ 1 := fun k ↦ (abs_le.mp <| by
    have hbk : ‖hHerm.eigenvectorBasis k‖ = 1 := hHerm.eigenvectorBasis.orthonormal.1 k
    have hm : matAct W (hHerm.eigenvectorBasis k) = ev k • hHerm.eigenvectorBasis k := by
      ext i; exact congrFun (hHerm.mulVec_eigenvectorBasis k) i
    have hle := norm_matAct_le W (hHerm.eigenvectorBasis k)
    simp only [hm, norm_smul, Real.norm_eq_abs, hbk, mul_one] at hle
    exact le_trans hle (Matrix.l2_opNorm_le_one_of_mem_doublyStochastic hW.2.1)).2
  obtain ⟨r, hr⟩ := (Polynomial.exists_eval_eq_iff ev
    (fun k ↦ Real.sqrt (Real.sqrt (1 - ev k)))).mpr (fun _ _ hij ↦ by rw [hij])
  let q : ℝ[X] := r * r
  have hq : ∀ k : Fin K, q.eval (ev k) = Real.sqrt (1 - ev k) := fun k ↦ by
    rw [Polynomial.eval_mul, hr k, Real.mul_self_sqrt (Real.sqrt_nonneg _)]
  have hB₀_psd : (Polynomial.aeval W q).PosSemidef := by
    have hsq : (Polynomial.aeval W r)ᴴ * Polynomial.aeval W r = Polynomial.aeval W q := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, (isSymm_aeval hW.1 r).eq, ← map_mul]
    exact hsq ▸ Matrix.posSemidef_conjTranspose_mul_self (Polynomial.aeval W r)
  have hB₀_sq : Polynomial.aeval W q * Polynomial.aeval W q = 1 - W := by
    have hp := haeval_eq (q * q) ((1 : ℝ[X]) - Polynomial.X) fun k ↦ by
      rw [Polynomial.eval_mul, hq k, Real.mul_self_sqrt (sub_nonneg.mpr (hev_le_one k))]; simp
    simpa [map_mul] using hp
  refine ⟨q, ?_, fun m ↦ by rw [lamHat_eq_of_valid hW m]; exact hq _⟩
  rw [← augMixMat_aeval W d q]
  have ha_nn := (posSemidef_one_sub_augMixMat_of_doublyStochastic hW.1 hW.2.1 d).nonneg
  have hb_nn : (0 : BlockMat K d) ≤ augMixMat (Polynomial.aeval W q) d :=
    (hB₀_psd.kronecker (Matrix.PosSemidef.one : (1 : Matrix (Fin d) (Fin d) ℝ).PosSemidef)).nonneg
  rw [CFC.sqrt_eq_iff _ _ ha_nn hb_nn, ← augMixMat_mul, hB₀_sq, augMixMat_sub, augMixMat_one]
end BlockIsometry

/-! ### 3. Assumption 4, Simultaneous Spectral Decomposition, Spectral Constants & Table 2 -/

/-- **Assumption 4 (Combination matrices)**. -/
def CombinationMatrixAssumption {K d₁ d₂ : ℕ} (W : Matrix (Fin K) (Fin K) ℝ)
    (M : CombinationMatrices K d₁ d₂) : Prop :=
  IsValidMixingMatrix W ∧
    (M.matAx.IsSymm ∧ M.matAx ∈ doublyStochastic ℝ (Fin K × Fin d₁)) ∧
    (M.matAy.IsSymm ∧ M.matAy ∈ doublyStochastic ℝ (Fin K × Fin d₂)) ∧
    (M.matCx.IsSymm ∧ M.matCx ∈ doublyStochastic ℝ (Fin K × Fin d₁)) ∧
    (M.matCy.IsSymm ∧ M.matCy ∈ doublyStochastic ℝ (Fin K × Fin d₂)) ∧
    (M.matBx.IsSymm ∧ M.matBy.IsSymm) ∧
    (HasConsensusNullspace M.matBx ∧ HasConsensusNullspace M.matBy) ∧
    (∃ pAx pBx pCx : ℝ[X], M.matAx = Polynomial.aeval (augMixMat W d₁) pAx ∧
      M.matBx = Polynomial.aeval (augMixMat W d₁) pBx ∧
      M.matCx = Polynomial.aeval (augMixMat W d₁) pCx) ∧
    (∃ pAy pBy pCy : ℝ[X], M.matAy = Polynomial.aeval (augMixMat W d₂) pAy ∧
      M.matBy = Polynomial.aeval (augMixMat W d₂) pBy ∧
      M.matCy = Polynomial.aeval (augMixMat W d₂) pCy)
theorem combinationMatrixAssumption_iff {K d₁ d₂ : ℕ} (W : Matrix (Fin K) (Fin K) ℝ)
    (M : CombinationMatrices K d₁ d₂) : CombinationMatrixAssumption W M ↔
      IsValidMixingMatrix W ∧
        (M.matAx.IsSymm ∧ M.matAx ∈ doublyStochastic ℝ (Fin K × Fin d₁)) ∧
        (M.matAy.IsSymm ∧ M.matAy ∈ doublyStochastic ℝ (Fin K × Fin d₂)) ∧
        (M.matCx.IsSymm ∧ M.matCx ∈ doublyStochastic ℝ (Fin K × Fin d₁)) ∧
        (M.matCy.IsSymm ∧ M.matCy ∈ doublyStochastic ℝ (Fin K × Fin d₂)) ∧
        (M.matBx.IsSymm ∧ M.matBy.IsSymm) ∧
        (HasConsensusNullspace M.matBx ∧ HasConsensusNullspace M.matBy) ∧
        (∃ pAx pBx pCx : ℝ[X], M.matAx = Polynomial.aeval (augMixMat W d₁) pAx ∧
          M.matBx = Polynomial.aeval (augMixMat W d₁) pBx ∧
          M.matCx = Polynomial.aeval (augMixMat W d₁) pCx) ∧
        (∃ pAy pBy pCy : ℝ[X], M.matAy = Polynomial.aeval (augMixMat W d₂) pAy ∧
          M.matBy = Polynomial.aeval (augMixMat W d₂) pBy ∧
          M.matCy = Polynomial.aeval (augMixMat W d₂) pCy) := by rfl

/-- Canonical extractor reading the `m`-th non-consensus mode eigenvalue of `A` (`0` if `d = 0`). -/
def extractModeEig {K d : ℕ} (W : Matrix (Fin K) (Fin K) ℝ) (A : BlockMat K d)
    (m : Fin (K - 1)) : ℝ :=
  if h : 0 < d then ((UHatBlock W d)ᵀ * A * UHatBlock W d) (m, ⟨0, h⟩) (m, ⟨0, h⟩) else 0
theorem extractModeEig_def {K d : ℕ} (W : Matrix (Fin K) (Fin K) ℝ) (A : BlockMat K d)
    (m : Fin (K - 1)) : extractModeEig W A m =
      if h : 0 < d then ((UHatBlock W d)ᵀ * A * UHatBlock W d) (m, ⟨0, h⟩) (m, ⟨0, h⟩) else 0 := by
  rfl
@[simp] theorem extractModeEig_aeval {K d : ℕ} [NeZero d] {W : Matrix (Fin K) (Fin K) ℝ}
    (hW : IsValidMixingMatrix W) (p : ℝ[X]) (m : Fin (K - 1)) :
    extractModeEig W (Polynomial.aeval (augMixMat W d) p) m = p.eval (lamHat W m) := by
  have hd : 0 < d := NeZero.pos d; rw [extractModeEig_def]; split_ifs
  simp [UHatBlock_transpose_mul_aeval_augMixMat_mul_UHatBlock hW d p]

section AssumptionConsequences
variable {K d₁ d₂ : ℕ} {W : Matrix (Fin K) (Fin K) ℝ} {M : CombinationMatrices K d₁ d₂}

/-- Non-consensus mode eigenvalues `λ_{a_x, m}` of `M.matAx` (`\eqref{proof:Ax_eigen}`). -/
def modeLamAx (W : Matrix (Fin K) (Fin K) ℝ) (M : CombinationMatrices K d₁ d₂) : Fin (K - 1) → ℝ :=
  extractModeEig W M.matAx
/-- Non-consensus mode eigenvalues `λ_{b_x, m}` of `M.matBx` (`\eqref{proof:Bx_eigen}`). -/
def modeLamBx (W : Matrix (Fin K) (Fin K) ℝ) (M : CombinationMatrices K d₁ d₂) : Fin (K - 1) → ℝ :=
  extractModeEig W M.matBx
/-- Non-consensus mode eigenvalues `λ_{c_x, m}` of `M.matCx` (`\eqref{proof:Cx_eigen}`). -/
def modeLamCx (W : Matrix (Fin K) (Fin K) ℝ) (M : CombinationMatrices K d₁ d₂) : Fin (K - 1) → ℝ :=
  extractModeEig W M.matCx
/-- Non-consensus mode eigenvalues `λ_{a_y, m}` of `M.matAy` (Section 3.2, line 1354). -/
def modeLamAy (W : Matrix (Fin K) (Fin K) ℝ) (M : CombinationMatrices K d₁ d₂) : Fin (K - 1) → ℝ :=
  extractModeEig W M.matAy
/-- Non-consensus mode eigenvalues `λ_{b_y, m}` of `M.matBy` (Section 3.2, line 1354). -/
def modeLamBy (W : Matrix (Fin K) (Fin K) ℝ) (M : CombinationMatrices K d₁ d₂) : Fin (K - 1) → ℝ :=
  extractModeEig W M.matBy
/-- Non-consensus mode eigenvalues `λ_{c_y, m}` of `M.matCy` (Section 3.2, line 1354). -/
def modeLamCy (W : Matrix (Fin K) (Fin K) ℝ) (M : CombinationMatrices K d₁ d₂) : Fin (K - 1) → ℝ :=
  extractModeEig W M.matCy

theorem modeLamAx_def (W : Matrix (Fin K) (Fin K) ℝ) (M : CombinationMatrices K d₁ d₂) :
    modeLamAx W M = extractModeEig W M.matAx := by rfl
theorem modeLamBx_def (W : Matrix (Fin K) (Fin K) ℝ) (M : CombinationMatrices K d₁ d₂) :
    modeLamBx W M = extractModeEig W M.matBx := by rfl
theorem modeLamCx_def (W : Matrix (Fin K) (Fin K) ℝ) (M : CombinationMatrices K d₁ d₂) :
    modeLamCx W M = extractModeEig W M.matCx := by rfl
theorem modeLamAy_def (W : Matrix (Fin K) (Fin K) ℝ) (M : CombinationMatrices K d₁ d₂) :
    modeLamAy W M = extractModeEig W M.matAy := by rfl
theorem modeLamBy_def (W : Matrix (Fin K) (Fin K) ℝ) (M : CombinationMatrices K d₁ d₂) :
    modeLamBy W M = extractModeEig W M.matBy := by rfl
theorem modeLamCy_def (W : Matrix (Fin K) (Fin K) ℝ) (M : CombinationMatrices K d₁ d₂) :
    modeLamCy W M = extractModeEig W M.matCy := by rfl

private def swapComb (M : CombinationMatrices K d₁ d₂) : CombinationMatrices K d₂ d₁ :=
  CombinationMatrices.mk M.matAy M.matAx M.matBy M.matBx M.matCy M.matCx
private lemma assumption_swap (hM : CombinationMatrixAssumption W M) :
    CombinationMatrixAssumption W (swapComb M) :=
  ⟨hM.1, hM.2.2.1, hM.2.1, hM.2.2.2.2.1, hM.2.2.2.1,
    ⟨hM.2.2.2.2.2.1.2, hM.2.2.2.2.2.1.1⟩, ⟨hM.2.2.2.2.2.2.1.2, hM.2.2.2.2.2.2.1.1⟩,
    hM.2.2.2.2.2.2.2.2, hM.2.2.2.2.2.2.2.1⟩
private lemma transpose_mul_of_exists_aeval {d : ℕ} (hW : IsValidMixingMatrix W)
    {A : BlockMat K d} (hA : ∃ p : ℝ[X], A = Polynomial.aeval (augMixMat W d) p) :
    (UHatBlock W d)ᵀ * A = modeDiagMat (extractModeEig W A) d * (UHatBlock W d)ᵀ ∧
      A * UHatBlock W d = UHatBlock W d * modeDiagMat (extractModeEig W A) d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · constructor <;> (ext ⟨_, j⟩ _; exact Fin.elim0 j)
  · have : NeZero d := ⟨Nat.ne_of_gt hd⟩; obtain ⟨p, rfl⟩ := hA
    rw [funext (extractModeEig_aeval hW p)]
    exact ⟨UHatBlock_transpose_mul_aeval_augMixMat hW d p, aeval_augMixMat_mul_UHatBlock hW d p⟩
private lemma extractModeEig_ne_zero_of_null {d : ℕ} [NeZero d] (hW : IsValidMixingMatrix W)
    {B : BlockMat K d} (hNull : HasConsensusNullspace B)
    (hPoly : ∃ p : ℝ[X], B = Polynomial.aeval (augMixMat W d) p) (m : Fin (K - 1)) :
    extractModeEig W B m ≠ 0 := by
  intro h0; have : NeZero K := ⟨by have := m.isLt; omega⟩
  let q₀ : Fin (K - 1) × Fin d := (m, ⟨0, NeZero.pos d⟩)
  let e_m : ReducedBlockVec K d := WithLp.toLp 2 (fun q ↦ if q = q₀ then (1 : ℝ) else 0)
  let v : BlockVec K d := matAct (UHatBlock W d) e_m
  have hdiag_e : matAct (modeDiagMat (extractModeEig W B) d) e_m = 0 := by
    ext q; simp only [ofLp_matAct, modeDiagMat_def, Matrix.mulVec_diagonal, PiLp.zero_apply, e_m]
    split_ifs with hq <;> simp_all [q₀]
  have hBv : matAct B v = 0 := by
    rw [← matAct_mul, (transpose_mul_of_exists_aeval hW hPoly).2, matAct_mul, hdiag_e,
      matAct_zero_right]
  have hv_eq : matAct (UHatBlock W d) e_m = consensusVec K (centroid v) :=
    (isInConsensus_iff_eq_consensusVec_centroid v).mp ((hNull v).mp hBv)
  have he_eq : e_m = 0 := by
    rw [← matAct_one e_m, ← UHatBlock_transpose_mul_self hW d, matAct_mul, hv_eq,
      matAct_UHatBlock_transpose_consensusVec hW]
  have h10 := congrFun (congrArg WithLp.ofLp he_eq) q₀; simp [e_m] at h10
private lemma inner_blockVec_consensusVec {d : ℕ} [NeZero K] (Z : BlockVec K d) (y : LocalVec d) :
    ⟪Z, consensusVec K y⟫ = (K : ℝ) * ⟪centroid Z, y⟫ := by
  have hKr : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  rw [inner_blockVec_eq_sum]; simp only [blockSlice_consensusVec, ← sum_inner, centroid_def,
    inner_smul_left, RCLike.conj_to_real, ← mul_assoc, mul_inv_cancel₀ hKr, one_mul]
private lemma aeval_augMixMat_consensusVec {d : ℕ} (hDS_W : W ∈ doublyStochastic ℝ (Fin K))
    (p : ℝ[X]) (y : LocalVec d) :
    matAct (Polynomial.aeval (augMixMat W d) p) (consensusVec K y) =
      p.eval 1 • consensusVec K y := by
  have hpow : ∀ n : ℕ, matAct (augMixMat W d ^ n) (consensusVec K y) = consensusVec K y := by
    intro n; induction n with
    | zero => simp [pow_zero]
    | succ n ih =>
      rw [pow_succ', matAct_mul, ih]
      exact matAct_augMixMat_eq_self_of_isInConsensus hDS_W (isInConsensus_consensusVec K y)
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, matAct_add_left, hp, hq, Polynomial.eval_add, add_smul]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      matAct_smul_left, hpow n, Polynomial.eval_monomial, one_pow, mul_one]
private lemma centroid_matAct_of_symm_ds_poly {d : ℕ} (hDS_W : W ∈ doublyStochastic ℝ (Fin K))
    {A : BlockMat K d} (hSymm : A.IsSymm) (hDS : A ∈ doublyStochastic ℝ (Fin K × Fin d))
    (hPoly : ∃ p : ℝ[X], A = Polynomial.aeval (augMixMat W d) p) (X : BlockVec K d) :
    centroid (matAct A X) = centroid X := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp [centroid_def]
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · ext j; exact Fin.elim0 j
    · have : NeZero K := ⟨Nat.ne_of_gt hK⟩; obtain ⟨p, hA⟩ := hPoly
      let oneLoc : LocalVec d := WithLp.toLp 2 (1 : Fin d → ℝ)
      have hone_act : matAct A (consensusVec K oneLoc) = consensusVec K oneLoc := by
        ext q; exact congrFun (mulVec_one_of_mem_doublyStochastic hDS) q
      have hp1 : p.eval 1 = 1 := by
        have heq := congrArg (fun v : BlockVec K d ↦ v (⟨0, hK⟩, ⟨0, hd⟩))
          ((hA ▸ aeval_augMixMat_consensusVec hDS_W p oneLoc).symm.trans hone_act)
        simpa [consensusVec_def, oneLoc] using heq
      apply ext_inner_right ℝ; intro y
      refine mul_left_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne K)) ?_
      rw [← inner_blockVec_consensusVec, ← inner_blockVec_consensusVec, inner_matAct_left,
        hSymm.eq, hA, aeval_augMixMat_consensusVec hDS_W p y, hp1, one_smul]
private lemma centroid_matAct_eq_zero_of_null {d : ℕ} {B : BlockMat K d}
    (hSymm : B.IsSymm) (hNull : HasConsensusNullspace B) (X : BlockVec K d) :
    centroid (matAct B X) = 0 := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp [centroid_def]
  · have : NeZero K := ⟨Nat.ne_of_gt hK⟩; apply ext_inner_right ℝ; intro y; rw [inner_zero_left]
    have h0 : (K : ℝ) * ⟪centroid (matAct B X), y⟫ = 0 := by
      rw [← inner_blockVec_consensusVec, inner_matAct_left, hSymm.eq,
        (hNull (consensusVec K y)).mpr (isInConsensus_consensusVec K y), inner_zero_right]
    exact (mul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr (NeZero.ne K))

theorem UHatBlock_transpose_mul_matAx (hM : CombinationMatrixAssumption W M) :
    (UHatBlock W d₁)ᵀ * M.matAx = modeDiagMat (modeLamAx W M) d₁ * (UHatBlock W d₁)ᵀ :=
  (transpose_mul_of_exists_aeval hM.1 (let ⟨p, _, _, h, _, _⟩ := hM.2.2.2.2.2.2.2.1; ⟨p, h⟩)).1
theorem UHatBlock_transpose_mul_matCx (hM : CombinationMatrixAssumption W M) :
    (UHatBlock W d₁)ᵀ * M.matCx = modeDiagMat (modeLamCx W M) d₁ * (UHatBlock W d₁)ᵀ :=
  (transpose_mul_of_exists_aeval hM.1 (let ⟨_, _, p, _, _, h⟩ := hM.2.2.2.2.2.2.2.1; ⟨p, h⟩)).1
theorem UHatBlock_transpose_mul_matBx (hM : CombinationMatrixAssumption W M) :
    (UHatBlock W d₁)ᵀ * M.matBx = modeDiagMat (modeLamBx W M) d₁ * (UHatBlock W d₁)ᵀ :=
  (transpose_mul_of_exists_aeval hM.1 (let ⟨_, p, _, _, h, _⟩ := hM.2.2.2.2.2.2.2.1; ⟨p, h⟩)).1
theorem UHatBlock_transpose_mul_matBx_sq (hM : CombinationMatrixAssumption W M) :
    (UHatBlock W d₁)ᵀ * M.matBx ^ 2 =
      modeDiagMat (fun m ↦ modeLamBx W M m ^ 2) d₁ * (UHatBlock W d₁)ᵀ := by
  rw [sq, ← Matrix.mul_assoc, UHatBlock_transpose_mul_matBx hM, Matrix.mul_assoc,
    UHatBlock_transpose_mul_matBx hM, ← Matrix.mul_assoc, modeDiagMat_mul]; simp only [sq]
theorem UHatBlock_transpose_mul_matAy (hM : CombinationMatrixAssumption W M) :
    (UHatBlock W d₂)ᵀ * M.matAy = modeDiagMat (modeLamAy W M) d₂ * (UHatBlock W d₂)ᵀ :=
  UHatBlock_transpose_mul_matAx (assumption_swap hM)
theorem UHatBlock_transpose_mul_matCy (hM : CombinationMatrixAssumption W M) :
    (UHatBlock W d₂)ᵀ * M.matCy = modeDiagMat (modeLamCy W M) d₂ * (UHatBlock W d₂)ᵀ :=
  UHatBlock_transpose_mul_matCx (assumption_swap hM)
theorem UHatBlock_transpose_mul_matBy (hM : CombinationMatrixAssumption W M) :
    (UHatBlock W d₂)ᵀ * M.matBy = modeDiagMat (modeLamBy W M) d₂ * (UHatBlock W d₂)ᵀ :=
  UHatBlock_transpose_mul_matBx (assumption_swap hM)
theorem UHatBlock_transpose_mul_matBy_sq (hM : CombinationMatrixAssumption W M) :
    (UHatBlock W d₂)ᵀ * M.matBy ^ 2 =
      modeDiagMat (fun m ↦ modeLamBy W M m ^ 2) d₂ * (UHatBlock W d₂)ᵀ := by
  rw [sq, ← Matrix.mul_assoc, UHatBlock_transpose_mul_matBy hM, Matrix.mul_assoc,
    UHatBlock_transpose_mul_matBy hM, ← Matrix.mul_assoc, modeDiagMat_mul]; simp only [sq]
theorem modeLamBx_ne_zero [NeZero d₁] (hM : CombinationMatrixAssumption W M) (m : Fin (K - 1)) :
    modeLamBx W M m ≠ 0 :=
  extractModeEig_ne_zero_of_null hM.1 hM.2.2.2.2.2.2.1.1
    (let ⟨_, p, _, _, h, _⟩ := hM.2.2.2.2.2.2.2.1; ⟨p, h⟩) m
theorem modeLamBx_sq_pos [NeZero d₁] (hM : CombinationMatrixAssumption W M) (m : Fin (K - 1)) :
    0 < modeLamBx W M m ^ 2 := sq_pos_of_ne_zero (modeLamBx_ne_zero hM m)
theorem modeLamBy_ne_zero [NeZero d₂] (hM : CombinationMatrixAssumption W M) (m : Fin (K - 1)) :
    modeLamBy W M m ≠ 0 := modeLamBx_ne_zero (assumption_swap hM) m
theorem modeLamBy_sq_pos [NeZero d₂] (hM : CombinationMatrixAssumption W M) (m : Fin (K - 1)) :
    0 < modeLamBy W M m ^ 2 := sq_pos_of_ne_zero (modeLamBy_ne_zero hM m)
theorem centroid_matAct_matAx (hM : CombinationMatrixAssumption W M) (X : BlockVec K d₁) :
    centroid (matAct M.matAx X) = centroid X :=
  centroid_matAct_of_symm_ds_poly hM.1.2.1 hM.2.1.1 hM.2.1.2
    (let ⟨p, _, _, h, _, _⟩ := hM.2.2.2.2.2.2.2.1; ⟨p, h⟩) X
theorem centroid_matAct_matCx (hM : CombinationMatrixAssumption W M) (X : BlockVec K d₁) :
    centroid (matAct M.matCx X) = centroid X :=
  centroid_matAct_of_symm_ds_poly hM.1.2.1 hM.2.2.2.1.1 hM.2.2.2.1.2
    (let ⟨_, _, p, _, _, h⟩ := hM.2.2.2.2.2.2.2.1; ⟨p, h⟩) X
theorem centroid_matAct_matBx (hM : CombinationMatrixAssumption W M) (X : BlockVec K d₁) :
    centroid (matAct M.matBx X) = 0 :=
  centroid_matAct_eq_zero_of_null hM.2.2.2.2.2.1.1 hM.2.2.2.2.2.2.1.1 X
theorem centroid_matAct_matAy (hM : CombinationMatrixAssumption W M) (Y : BlockVec K d₂) :
    centroid (matAct M.matAy Y) = centroid Y := centroid_matAct_matAx (assumption_swap hM) Y
theorem centroid_matAct_matCy (hM : CombinationMatrixAssumption W M) (Y : BlockVec K d₂) :
    centroid (matAct M.matCy Y) = centroid Y := centroid_matAct_matCx (assumption_swap hM) Y
theorem centroid_matAct_matBy (hM : CombinationMatrixAssumption W M) (Y : BlockVec K d₂) :
    centroid (matAct M.matBy Y) = 0 := centroid_matAct_matBx (assumption_swap hM) Y
theorem spectral_decomp_x [NeZero K] (hM : CombinationMatrixAssumption W M) :
    M.matAx = consensusMat K d₁ +
        UHatBlock W d₁ * modeDiagMat (modeLamAx W M) d₁ * (UHatBlock W d₁)ᵀ ∧
      M.matCx = consensusMat K d₁ +
        UHatBlock W d₁ * modeDiagMat (modeLamCx W M) d₁ * (UHatBlock W d₁)ᵀ ∧
      M.matBx ^ 2 =
        UHatBlock W d₁ * modeDiagMat (fun m ↦ modeLamBx W M m ^ 2) d₁ *
          (UHatBlock W d₁)ᵀ := by
  obtain ⟨pAx, pBx, pCx, hAx, hBx, hCx⟩ := hM.2.2.2.2.2.2.2.1
  have hcons : ∀ {A : BlockMat K d₁}, A.IsSymm →
      (∀ X, centroid (matAct A X) = centroid X) → A * consensusMat K d₁ = consensusMat K d₁ := by
    intro A hSymm hcent
    have hleft : consensusMat K d₁ * A = consensusMat K d₁ := Matrix.toEuclideanLin.injective <| by
      ext X p; simpa [matAct_eq_toEuclideanLin] using congrArg (fun v : BlockVec K d₁ ↦ v p)
        (by rw [matAct_mul, matAct_consensusMat, hcent X, matAct_consensusMat] :
          matAct (consensusMat K d₁ * A) X = matAct (consensusMat K d₁) X)
    rw [← consensusMat_transpose K d₁, ← hSymm.eq, ← Matrix.transpose_mul, hleft,
      consensusMat_transpose]
  have hBx_cons : M.matBx ^ 2 * consensusMat K d₁ = 0 := Matrix.toEuclideanLin.injective <| by
    ext X p; simpa [matAct_eq_toEuclideanLin] using congrArg (fun v : BlockVec K d₁ ↦ v p)
      (by rw [sq, matAct_mul, matAct_mul, matAct_consensusMat,
            (hM.2.2.2.2.2.2.1.1 _).mpr (isInConsensus_consensusVec K _), matAct_zero_right] :
        matAct (M.matBx ^ 2 * consensusMat K d₁) X = 0)
  have hsplit : ∀ B : BlockMat K d₁, B = B * consensusMat K d₁ + B * (1 - consensusMat K d₁) :=
    fun B ↦ by rw [mul_sub, mul_one, add_sub_cancel]
  have hBx_mul := (transpose_mul_of_exists_aeval hM.1 ⟨pBx, hBx⟩).2; refine ⟨?_, ?_, ?_⟩
  · rw [hsplit M.matAx, hcons hM.2.1.1 (centroid_matAct_matAx hM),
      ← UHatBlock_mul_transpose_self hM.1 d₁, ← Matrix.mul_assoc,
      (transpose_mul_of_exists_aeval hM.1 ⟨pAx, hAx⟩).2]; rfl
  · rw [hsplit M.matCx, hcons hM.2.2.2.1.1 (centroid_matAct_matCx hM),
      ← UHatBlock_mul_transpose_self hM.1 d₁, ← Matrix.mul_assoc,
      (transpose_mul_of_exists_aeval hM.1 ⟨pCx, hCx⟩).2]; rfl
  · rw [hsplit (M.matBx ^ 2), hBx_cons, zero_add, ← UHatBlock_mul_transpose_self hM.1 d₁,
      sq M.matBx, ← Matrix.mul_assoc, Matrix.mul_assoc M.matBx M.matBx, hBx_mul,
      ← Matrix.mul_assoc M.matBx, hBx_mul, Matrix.mul_assoc (UHatBlock W d₁), modeDiagMat_mul]
    simp only [sq, modeLamBx]
theorem spectral_decomp_y [NeZero K] (hM : CombinationMatrixAssumption W M) :
    M.matAy = consensusMat K d₂ +
        UHatBlock W d₂ * modeDiagMat (modeLamAy W M) d₂ * (UHatBlock W d₂)ᵀ ∧
      M.matCy = consensusMat K d₂ +
        UHatBlock W d₂ * modeDiagMat (modeLamCy W M) d₂ * (UHatBlock W d₂)ᵀ ∧
      M.matBy ^ 2 =
        UHatBlock W d₂ * modeDiagMat (fun m ↦ modeLamBy W M m ^ 2) d₂ *
          (UHatBlock W d₂)ᵀ :=
  spectral_decomp_x (assumption_swap hM)

/-! ### 4. Spectral Constants (`\eqref{1648}`) & Table 2 Verification -/

private def finSupAbs {m : ℕ} (f : Fin m → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin m)).Nonempty then Finset.univ.sup' h (fun i ↦ |f i|) else 0
private def finInfSq {m : ℕ} (f : Fin m → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin m)).Nonempty then Finset.univ.inf' h (fun i ↦ f i ^ 2) else 1
/-- Largest non-consensus eigenvalue magnitude `λ_{a_x} = max_m |λ_{a_x, m}|` (`0` if `K ≤ 1`). -/
def lamMaxAx (W : Matrix (Fin K) (Fin K) ℝ) (M : CombinationMatrices K d₁ d₂) : ℝ :=
  finSupAbs (modeLamAx W M)
/-- Largest non-consensus eigenvalue magnitude `λ_{a_y} = max_m |λ_{a_y, m}|` (`0` if `K ≤ 1`). -/
def lamMaxAy (W : Matrix (Fin K) (Fin K) ℝ) (M : CombinationMatrices K d₁ d₂) : ℝ :=
  finSupAbs (modeLamAy W M)
/-- Joint outer combination spectral constant `λ_a = max{λ_{a_x}, λ_{a_y}}` (line 1648). -/
def lamMaxA (W : Matrix (Fin K) (Fin K) ℝ) (M : CombinationMatrices K d₁ d₂) : ℝ :=
  max (lamMaxAx W M) (lamMaxAy W M)
/-- Smallest squared non-consensus `x`-constraint eigenvalue (`1` if `K ≤ 1`, line 1648). -/
def lamMinBxSq (W : Matrix (Fin K) (Fin K) ℝ) (M : CombinationMatrices K d₁ d₂) : ℝ :=
  finInfSq (modeLamBx W M)
/-- Smallest squared non-consensus `y`-constraint eigenvalue (`1` if `K ≤ 1`, line 1648). -/
def lamMinBySq (W : Matrix (Fin K) (Fin K) ℝ) (M : CombinationMatrices K d₁ d₂) : ℝ :=
  finInfSq (modeLamBy W M)
/-- Inverse joint consensus-constraint spectral constant `1 / underline{λ_b^2}` (line 1648). -/
def invLamMinBSq (W : Matrix (Fin K) (Fin K) ℝ) (M : CombinationMatrices K d₁ d₂) : ℝ :=
  max (lamMinBxSq W M)⁻¹ (lamMinBySq W M)⁻¹
theorem lamMaxA_def (W : Matrix (Fin K) (Fin K) ℝ) (M : CombinationMatrices K d₁ d₂) :
    lamMaxA W M = max (lamMaxAx W M) (lamMaxAy W M) := by rfl
theorem invLamMinBSq_def (W : Matrix (Fin K) (Fin K) ℝ) (M : CombinationMatrices K d₁ d₂) :
    invLamMinBSq W M = max (lamMinBxSq W M)⁻¹ (lamMinBySq W M)⁻¹ := by rfl
private lemma sup_abs_nonneg_and_norm {m d : ℕ} (f : Fin m → ℝ) :
    0 ≤ finSupAbs f ∧ ‖modeDiagMat f d‖ ≤ finSupAbs f := by
  have hnn : 0 ≤ finSupAbs f := by
    unfold finSupAbs; split_ifs with h
    · obtain ⟨i, hi⟩ := h; exact le_trans (abs_nonneg _) (Finset.le_sup' (fun i ↦ |f i|) hi)
    · exact le_rfl
  refine ⟨hnn, norm_modeDiagMat_le hnn fun i ↦ ?_⟩; unfold finSupAbs; split_ifs with h
  · exact Finset.le_sup' (fun i ↦ |f i|) (Finset.mem_univ i)
  · exact (h ⟨i, Finset.mem_univ i⟩).elim
private lemma inf_sq_pos_and_norm_inv {m d : ℕ} {f : Fin m → ℝ} (hf : ∀ i, 0 < f i ^ 2) :
    0 < finInfSq f ∧ ‖modeDiagMat (fun i ↦ (f i)⁻¹) d‖ ^ 2 ≤ (finInfSq f)⁻¹ := by
  have hc : 0 < finInfSq f := by
    unfold finInfSq; split_ifs with h
    · exact (Finset.lt_inf'_iff h).mpr fun i _ ↦ hf i
    · exact zero_lt_one
  have hle : ‖modeDiagMat (fun i ↦ (f i)⁻¹) d‖ ≤ (Real.sqrt (finInfSq f))⁻¹ :=
    norm_modeDiagMat_le (inv_nonneg.mpr (Real.sqrt_nonneg _)) fun i ↦ by
      have hmin : finInfSq f ≤ f i ^ 2 := by
        unfold finInfSq; split_ifs with h
        · exact Finset.inf'_le (fun i ↦ f i ^ 2) (Finset.mem_univ i)
        · exact (h ⟨i, Finset.mem_univ i⟩).elim
      rw [abs_inv]; exact inv_anti₀ (Real.sqrt_pos.mpr hc)
        (by simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hmin)
  exact ⟨hc, by simpa [inv_pow, Real.sq_sqrt (le_of_lt hc)] using
    pow_le_pow_left₀ (norm_nonneg _) hle 2⟩
theorem lamMaxAx_nonneg (W : Matrix (Fin K) (Fin K) ℝ) (M : CombinationMatrices K d₁ d₂) :
    0 ≤ lamMaxAx W M := (sup_abs_nonneg_and_norm (d := 0) (modeLamAx W M)).1
theorem lamMaxAy_nonneg (W : Matrix (Fin K) (Fin K) ℝ) (M : CombinationMatrices K d₁ d₂) :
    0 ≤ lamMaxAy W M := (sup_abs_nonneg_and_norm (d := 0) (modeLamAy W M)).1
theorem lamMaxA_nonneg (W : Matrix (Fin K) (Fin K) ℝ) (M : CombinationMatrices K d₁ d₂) :
    0 ≤ lamMaxA W M := le_trans (lamMaxAx_nonneg W M) (le_max_left _ _)
theorem lamMinBxSq_pos [NeZero d₁] (hM : CombinationMatrixAssumption W M) :
    0 < lamMinBxSq W M := (inf_sq_pos_and_norm_inv (d := 0) (modeLamBx_sq_pos hM)).1
theorem lamMinBySq_pos [NeZero d₂] (hM : CombinationMatrixAssumption W M) :
    0 < lamMinBySq W M := (inf_sq_pos_and_norm_inv (d := 0) (modeLamBy_sq_pos hM)).1
theorem norm_modeDiagMat_modeLamAx_le (W : Matrix (Fin K) (Fin K) ℝ)
    (M : CombinationMatrices K d₁ d₂) : ‖modeDiagMat (modeLamAx W M) d₁‖ ≤ lamMaxA W M :=
  le_trans (sup_abs_nonneg_and_norm (modeLamAx W M)).2 (le_max_left _ _)
theorem norm_modeDiagMat_modeLamAy_le (W : Matrix (Fin K) (Fin K) ℝ)
    (M : CombinationMatrices K d₁ d₂) : ‖modeDiagMat (modeLamAy W M) d₂‖ ≤ lamMaxA W M :=
  le_trans (sup_abs_nonneg_and_norm (modeLamAy W M)).2 (le_max_right _ _)
theorem norm_modeDiagMat_inv_modeLamBx_sq_le [NeZero d₁] (hM : CombinationMatrixAssumption W M) :
    ‖modeDiagMat (fun m ↦ (modeLamBx W M m)⁻¹) d₁‖ ^ 2 ≤ invLamMinBSq W M :=
  le_trans (inf_sq_pos_and_norm_inv (modeLamBx_sq_pos hM)).2 (le_max_left _ _)
theorem norm_modeDiagMat_inv_modeLamBy_sq_le [NeZero d₂] (hM : CombinationMatrixAssumption W M) :
    ‖modeDiagMat (fun m ↦ (modeLamBy W M m)⁻¹) d₂‖ ^ 2 ≤ invLamMinBSq W M :=
  le_trans (inf_sq_pos_and_norm_inv (modeLamBy_sq_pos hM)).2 (le_max_right _ _)
end AssumptionConsequences

section TableTwoVerification
variable {K : ℕ} {W : Matrix (Fin K) (Fin K) ℝ}
theorem hasConsensusNullspace_one_sub_augMixMat (hW : IsValidMixingMatrix W) (d : ℕ) :
    HasConsensusNullspace ((1 : BlockMat K d) - augMixMat W d) := by
  rw [hasConsensusNullspace_iff]; intro X; refine ⟨fun hX ↦ ?_, fun hX ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos K with rfl | hK
    · rw [isInConsensus_iff]; intro k₁; exact Fin.elim0 k₁
    · have : NeZero K := ⟨Nat.ne_of_gt hK⟩; let p : ℝ[X] := 1 - Polynomial.X
      have hmul : matAct (modeDiagMat (fun m ↦ p.eval (lamHat W m)) d)
          (matAct (UHatBlock W d)ᵀ X) = 0 := by
        rw [← matAct_mul, ← UHatBlock_transpose_mul_aeval_augMixMat hW d p, matAct_mul]
        simpa [p] using congrArg (matAct (UHatBlock W d)ᵀ) hX
      have hUX : matAct (UHatBlock W d)ᵀ X = 0 := by
        ext ⟨m, j⟩; have hqj := congrArg (fun v : ReducedBlockVec K d ↦ v (m, j)) hmul
        simp only [ofLp_matAct, modeDiagMat_def, Matrix.mulVec_diagonal, PiLp.zero_apply, p,
          Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X] at hqj
        exact (mul_eq_zero.mp hqj).resolve_left
          (by linarith [(abs_lt.mp (abs_lamHat_lt_one hW m)).2])
      have hnorm := norm_matAct_UHatBlock_transpose_sq hW X
      rw [hUX, norm_zero, sq, mul_zero, eq_comm, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hnorm
      exact (isInConsensus_iff_eq_consensusVec_centroid X).mpr hnorm
  · rw [matAct_sub_left, matAct_one, matAct_augMixMat_eq_self_of_isInConsensus hW.2.1 hX, sub_self]
theorem hasConsensusNullspace_sqrt_one_sub_augMixMat (hW : IsValidMixingMatrix W) (d : ℕ) :
    HasConsensusNullspace (CFC.sqrt ((1 : BlockMat K d) - augMixMat W d)) := by
  set B := CFC.sqrt ((1 : BlockMat K d) - augMixMat W d)
  have hsq := sqrt_one_sub_augMixMat_mul_self (posSemidef_one_sub_of_doublyStochastic hW.1 hW.2.1) d
  rw [hasConsensusNullspace_iff]; intro X; rw [← (hasConsensusNullspace_one_sub_augMixMat hW d X)]
  refine ⟨fun hBX ↦ by rw [← hsq, matAct_mul, hBX, matAct_zero_right], fun hSX ↦ ?_⟩
  have hnorm : ‖matAct B X‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_matAct_left, (isSymm_sqrt_one_sub_augMixMat W d).eq,
      ← matAct_mul, hsq, hSX, inner_zero_right]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
private def HasDSPoly (W : Matrix (Fin K) (Fin K) ℝ) (A : ∀ d, BlockMat K d) : Prop :=
  ∀ d, A d ∈ doublyStochastic ℝ (Fin K × Fin d) ∧
    ∃ p : ℝ[X], A d = Polynomial.aeval (augMixMat W d) p
private def HasNullPoly (W : Matrix (Fin K) (Fin K) ℝ) (B : ∀ d, BlockMat K d) : Prop :=
  ∀ d, HasConsensusNullspace (B d) ∧ ∃ p : ℝ[X], B d = Polynomial.aeval (augMixMat W d) p
private lemma mkSymmAssumption (hW : IsValidMixingMatrix W) (A B C : ∀ d, BlockMat K d)
    (hA : HasDSPoly W A) (hB : HasNullPoly W B) (hC : HasDSPoly W C) (d₁ d₂ : ℕ) :
    CombinationMatrixAssumption W
      (CombinationMatrices.mk (A d₁) (A d₂) (B d₁) (B d₂) (C d₁) (C d₂)) := by
  have symm : ∀ {d} {M : BlockMat K d},
      (∃ p : ℝ[X], M = Polynomial.aeval (augMixMat W d) p) → M.IsSymm :=
    fun ⟨p, hp⟩ ↦ hp ▸ isSymm_aeval (isSymm_augMixMat hW.1 _) p
  have poly : ∀ d, ∃ pA pB pC : ℝ[X], A d = Polynomial.aeval (augMixMat W d) pA ∧
      B d = Polynomial.aeval (augMixMat W d) pB ∧ C d = Polynomial.aeval (augMixMat W d) pC :=
    fun d ↦ let ⟨pA, hpA⟩ := (hA d).2; let ⟨pB, hpB⟩ := (hB d).2; let ⟨pC, hpC⟩ := (hC d).2
      ⟨pA, pB, pC, hpA, hpB, hpC⟩
  exact ⟨hW, ⟨symm (hA d₁).2, (hA d₁).1⟩, ⟨symm (hA d₂).2, (hA d₂).1⟩,
    ⟨symm (hC d₁).2, (hC d₁).1⟩, ⟨symm (hC d₂).2, (hC d₂).1⟩,
    ⟨symm (hB d₁).2, symm (hB d₂).2⟩, ⟨(hB d₁).1, (hB d₂).1⟩, poly d₁, poly d₂⟩
private lemma ds_poly_one (hW : IsValidMixingMatrix W) : HasDSPoly W (fun _ ↦ 1) :=
  fun _ ↦ let _ := hW; ⟨Submonoid.one_mem _, 1, by simp⟩
private lemma ds_poly_aug (hW : IsValidMixingMatrix W) : HasDSPoly W (augMixMat W) :=
  fun d ↦ ⟨mem_doublyStochastic_augMixMat hW.2.1 d, Polynomial.X, by simp⟩
private lemma ds_poly_aug_sq (hW : IsValidMixingMatrix W) :
    HasDSPoly W (fun d ↦ augMixMat W d ^ 2) :=
  fun d ↦ ⟨Submonoid.pow_mem _ (mem_doublyStochastic_augMixMat hW.2.1 d) 2, Polynomial.X ^ 2,
    by simp⟩
private lemma null_poly_sub (hW : IsValidMixingMatrix W) :
    HasNullPoly W (fun d ↦ (1 : BlockMat K d) - augMixMat W d) :=
  fun d ↦ ⟨hasConsensusNullspace_one_sub_augMixMat hW d, (1 : ℝ[X]) - Polynomial.X, by simp⟩
private lemma null_poly_sqrt (hW : IsValidMixingMatrix W) :
    HasNullPoly W (fun d ↦ CFC.sqrt ((1 : BlockMat K d) - augMixMat W d)) :=
  fun d ↦ let ⟨q, hq, _⟩ := exists_aeval_eq_sqrt_one_sub_augMixMat hW d
    ⟨hasConsensusNullspace_sqrt_one_sub_augMixMat hW d, q, hq⟩
theorem combinationMatrixAssumption_edMatrices (hW : IsValidMixingMatrix W) (d₁ d₂ : ℕ) :
    CombinationMatrixAssumption W (edMatrices W d₁ d₂) :=
  mkSymmAssumption hW (augMixMat W) (fun d ↦ CFC.sqrt (1 - augMixMat W d)) (fun _ ↦ 1)
    (ds_poly_aug hW) (null_poly_sqrt hW) (ds_poly_one hW) d₁ d₂
theorem combinationMatrixAssumption_extraMatrices (hW : IsValidMixingMatrix W) (d₁ d₂ : ℕ) :
    CombinationMatrixAssumption W (extraMatrices W d₁ d₂) :=
  mkSymmAssumption hW (fun _ ↦ 1) (fun d ↦ CFC.sqrt (1 - augMixMat W d)) (augMixMat W)
    (ds_poly_one hW) (null_poly_sqrt hW) (ds_poly_aug hW) d₁ d₂
theorem combinationMatrixAssumption_atcGtMatrices (hW : IsValidMixingMatrix W) (d₁ d₂ : ℕ) :
    CombinationMatrixAssumption W (atcGtMatrices W d₁ d₂) :=
  mkSymmAssumption hW (fun d ↦ augMixMat W d ^ 2) (fun d ↦ 1 - augMixMat W d) (fun _ ↦ 1)
    (ds_poly_aug_sq hW) (null_poly_sub hW) (ds_poly_one hW) d₁ d₂
theorem combinationMatrixAssumption_semiAtcGtMatrices (hW : IsValidMixingMatrix W) (d₁ d₂ : ℕ) :
    CombinationMatrixAssumption W (semiAtcGtMatrices W d₁ d₂) :=
  mkSymmAssumption hW (augMixMat W) (fun d ↦ 1 - augMixMat W d) (augMixMat W)
    (ds_poly_aug hW) (null_poly_sub hW) (ds_poly_aug hW) d₁ d₂
theorem combinationMatrixAssumption_nonAtcGtMatrices (hW : IsValidMixingMatrix W) (d₁ d₂ : ℕ) :
    CombinationMatrixAssumption W (nonAtcGtMatrices W d₁ d₂) :=
  mkSymmAssumption hW (fun _ ↦ 1) (fun d ↦ 1 - augMixMat W d) (fun d ↦ augMixMat W d ^ 2)
    (ds_poly_one hW) (null_poly_sub hW) (ds_poly_aug_sq hW) d₁ d₂
end TableTwoVerification
theorem combinationMatrixAssumption_ed_twoAgentMixMat {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (d₁ d₂ : ℕ) :
    CombinationMatrixAssumption (twoAgentMixMat p) (edMatrices (twoAgentMixMat p) d₁ d₂) :=
  combinationMatrixAssumption_edMatrices (isValidMixingMatrix_twoAgentMixMat hp0 hp1) d₁ d₂
end
end Papers.arxiv_2512_13920
